// Check working notes with the same Markdown and KaTeX builds as the dashboard.
// Run from this checkout with node graph/github_math.cjs [path.md ...].
// --write-previews refreshes only the long-file reading pages in graph/math/.
'use strict';
const fs = require('node:fs');
const {execFileSync} = require('node:child_process');
const {createHash} = require('node:crypto');
const path = require('node:path');
const vm = require('node:vm');
const assert = require('node:assert/strict');

const root = path.resolve(__dirname, '..');
const read = file => fs.readFileSync(path.resolve(root, file), 'utf8');
const html = read('graph/research-tree.html');
const context = vm.createContext({});
for (const [, script] of html.matchAll(/<script data-(?:markdown|katex)="(?![^"]*auto-render)[^"]*">([\s\S]*?)<\/script>/g)) {
  vm.runInContext(script, context);
}
const app = html.slice(html.lastIndexOf('<script>') + 8);
const rules = app.slice(app.indexOf('const markdown='), app.indexOf('function sourceHref'));
const md = vm.runInContext('const esc = x => x;\n' + rules + '\nmarkdown', context);
const tick = String.fromCharCode(96);
const protectedOpen = '$' + tick;
const blocked = /\\(?:DeclareMathOperator|DeclarePairedDelimiters|renewtagform|newtagform|colorbox|fcolorbox|hphantom|vphantom|phantom|operatorname|Newextarrow|definecolor|mathchoice|unicode|mmlToken|tag\b)/;
const longFiles = ['STATE.md', 'STRATEGY.md', 'FRONTIER.md', 'branches/sampler-counterexamples.md', 'graph/index.md', 'metrics/iterations.md'];

// The catalogue identifies these published paragraphs by SHA-256 of the exact
// source line. Convert their inline math only in the GitHub reading copy.
function indexForGitHub(src) {
  const keys = new Set(read('catalogue/members.tsv').split('\n').map(s => s.split('\t')[0]));
  return src.split('\n').map(line => {
    if (/^[|#]/.test(line) || !/\\\(|\$/.test(line)) return line;
    const id = createHash('sha256').update(line).digest('hex').slice(0, 16);
    if (!keys.has('passage/' + id)) return line;
    let result = '', start = 0;
    for (const token of md.parseInline(line, {})[0].children) {
      if (token.type !== 'math_inline') continue;
      const end = token.markup === '\\(' ? '\\)' : token.markup === '$' ? '$' : tick + '$';
      const raw = token.markup + token.content + end, at = line.indexOf(raw, start);
      assert.ok(at >= start, 'Cannot locate published expression ' + raw);
      const tex = token.content.replace(/\\operatorname\{(\w+)\}/g, '\\mathop{\\mathrm{$1}}\\nolimits')
        .replace(/<(?=[a-zA-Z/!])/g, '\\lt ').replace(/\]>/g, ']\\gt ');
      result += line.slice(start, at) + protectedOpen + tex + tick + '$';
      start = at + raw.length;
    }
    return result + line.slice(start);
  }).join('\n');
}

function* formulas(blocks) {
  let row;
  for (const block of blocks) {
    if (block.type === 'tr_open') row = block.map;
    if (block.type === 'tr_close') row = null;
    for (const t of block.children || [block]) {
      const inline = t.type === 'math_inline';
      if (inline || t.type === 'math_block' || (t.type === 'fence' && t.info.trim() === 'math')) {
        yield {t, inline, line: (block.map || row)[0] + 1};
      }
    }
  }
}

function source(file) {
  const raw = read(file);
  return file === 'graph/index.md' ? indexForGitHub(raw) : raw;
}
function check(file, src, cache = new Set()) {
  const blocks = md.parse(src, {});
  const lines = src.split('\n');
  const fail = (line, reason) => { throw Error(file + ':' + line + ' ' + reason); };
  let count = 0, cost = 0;
  for (const {t, inline, line} of formulas(blocks)) {
    const tex = t.content.trim(), key = Number(inline) + tex;
    const bad = tex.match(blocked);
    if (bad) fail(line, 'Replace ' + bad[0] + ' for GitHub');
    if (inline && t.markup !== protectedOpen && (t.markup !== '$' || /\\[^a-zA-Z]|[*<>|&~]/.test(tex))) {
      fail(line, 'Use backticks inside dollars for ' + tex);
    }
    if (inline && t.markup === '$' && !plainBoundary(t, lines, line)) fail(line, 'Protect the inline boundary of ' + tex);
    if (!inline && t.type !== 'fence') fail(line, 'Use a math fence');
    if (!inline && (t.level || !lines[line - 1].startsWith(tick.repeat(3) + 'math'))) {
      fail(line, 'Start the math fence at column one, outside any list or quotation');
    }
    if (!inline && /\\[ \t]*\n/.test(t.content)) fail(line, 'Use \\space or \\\\[0pt] at the end of a line');
    if (/<[a-zA-Z/!]|\]>/.test(tex)) fail(line, 'Use \\lt or \\gt for HTML-sensitive comparisons');
    const size = tex.split('{').length;
    if (size > 1000) fail(line, 'Split this formula at a mathematical boundary');
    cost += size;
    count++;
    if (cache.has(key)) continue;
    try {
      context.katex.renderToString(tex, {displayMode: !inline, strict: 'ignore', throwOnError: true});
    } catch (e) { fail(line, e.message); }
    cache.add(key);
  }
  // A misindented list continuation or a table pipe can hide an entire formula.
  const literal = new Set();
  for (const block of blocks) {
    if (block.type === 'fence' || block.type === 'code_block') {
      for (let i = block.map[0]; i < block.map[1]; i++) literal.add(i);
    }
  }
  lines.forEach((s, i) => {
    if (literal.has(i)) return;
    if (/^\s*(?:\\\[|\\\]|\$\$)\s*$/.test(s) || (/^\s*\|/.test(s) && /\\\([^)]*\\\)/.test(s))) {
      fail(i + 1, 'Math delimiter lost in Markdown');
    }
  });
  if (cost > 2000 && !longFiles.includes(file)) fail(1, 'Split this GitHub page before its math budget runs out');
  return count;
}
function plainBoundary(t, lines, line) {
  // Inline blocks can span lines. Consult the source, since the parser has already stripped whitespace.
  const raw = '$' + t.content + '$';
  for (let i = line - 1; i < lines.length && lines[i].trim(); i++) {
    for (let j = lines[i].indexOf(raw); j >= 0; j = lines[i].indexOf(raw, j + raw.length)) {
      if ((!j || /[\s(]/.test(lines[i][j-1])) && !/[\p{L}\p{N}_]/u.test(lines[i][j+raw.length] || '')) return true;
    }
  }
  return false;
}

function audit(files) {
  if (!files.length) {
    // Check staged notes too. Untracked drafts from other people may be incomplete.
    files = execFileSync('git', ['ls-files', '-z', '--', '*.md'],
      {cwd: root, encoding: 'utf8', maxBuffer: 8 * 1024 * 1024}).split('\0').filter(Boolean);
    for (const name of fs.readdirSync(path.join(root, 'graph/math'))) {
      if (name.endsWith('.md')) files.push('graph/math/' + name);
    }
    files = [...new Set(files)];
  }
  const cache = new Set(), errors = [];
  let count = 0;
  for (const file of files) {
    try { count += check(file, source(file), cache); } catch (e) { errors.push(e.message); }
  }
  if (errors.length) throw Error(errors.length + ' file(s) need attention\n' + errors.slice(0, 12).join('\n'));
  return {files: files.length, expressions: count, distinct: cache.size};
}

// GitHub omits the entire rich preview for these oversized documents. Keep
// complete, contiguous Markdown blocks so tables, links and list depth survive.
function previews() {
  const dir = 'graph/math', pages = new Map();
  const intro = ['# Equations from long research notes', '',
    'These pages show the paragraphs, lists and tables containing math from files too large for GitHub’s preview. Each excerpt links back to its source.', ''];
  const sequence = blocks => Array.from(formulas(blocks), ({inline, t}) => Number(inline) + t.content.trim());
  for (const file of longFiles) {
    const src = source(file), lines = src.split('\n'), blocks = md.parse(src, {});
    const byLine = new Map(), chunks = [];
    for (const {line, t} of formulas(blocks)) byLine.set(line, (byLine.get(line) || 0) + t.content.split('{').length);
    const hrefs = new Set(blocks.flatMap(b => (b.children || []).filter(t => t.type === 'link_open').map(t => t.attrGet('href'))));
    const orig = path.posix.relative(dir, file);
    const relative = link => link.startsWith('#') ? orig + link : path.posix.join(path.posix.dirname(orig), link);
    const title = lines[0].replace(/^# /, '');
    let page = '', cost = 0, previous = -1;
    for (const b of blocks) {
      if (!b.map || b.level || b.type === 'inline') continue;
      const [i, j] = b.map;
      let weight = 0;
      for (let line = i+1; line <= j; line++) weight += byLine.get(line) || 0;
      if (!weight) continue;
      const text = lines.slice(i, j).join('\n').replace(/\]\((<?)(?![a-z]+:|\/)([^)>\s]+)(>?)\)/gi,
        (link, open, href, close) => hrefs.has(md.normalizeLink(href)) ? '](' + open + relative(href) + close + ')' : link);
      if (page && (cost + weight > 1250 || Buffer.byteLength(text) + Buffer.byteLength(page) > 212000)) {
        chunks.push(page); page = ''; cost = 0; previous = -1;
      }
      if (i > previous + 1 || !page) page += '[Source line ' + (i+1) + '](' + orig + '#L' + (i+1) + ')\n\n';
      page += text + '\n\n'; cost += weight; previous = j;
    }
    if (page) chunks.push(page);
    const stem = path.posix.basename(file, '.md').toLowerCase();
    const names = chunks.map((_, i) => stem + '-' + (i+1) + '.md');
    const links = names.map((name, i) => '[Part ' + (i+1) + '](' + name + ')');
    intro.push('- [' + title + '](' + orig + ') · ' + links.join(' · '));
    const actual = [];
    chunks.forEach((body, i) => {
      const nav = '[All notes](README.md) · [Full source](' + orig + ') · ' +
        links.map((link, j) => i === j ? '**Part ' + (j+1) + '**' : link).join(' · ');
      const view = '# ' + title + '\n\n' + nav + '\n\n' + body + nav + '\n';
      const rendered = md.parse(view, {});
      actual.push(...sequence(rendered));
      pages.set(names[i], view);
    });
    assert.deepEqual(actual, sequence(blocks), 'Reading pages changed the equations in ' + file);
  }
  intro.push('', 'The original files remain authoritative. Refresh these pages with ' + tick + 'node graph/github_math.cjs --write-previews' + tick + '.', '');
  pages.set('README.md', intro.join('\n'));
  return pages;
}

function writePreviews() {
  const pages = previews();
  const dir = path.join(root, 'graph/math');
  const cache = new Set();
  for (const [name, text] of pages) check('graph/math/' + name, text, cache);
  fs.mkdirSync(dir, {recursive: true});
  for (const [name, text] of pages) fs.writeFileSync(path.join(dir, name), text);
  console.log('Wrote ' + pages.size + ' GitHub reading pages.');
}

module.exports = {md, context, check, audit, previews};
if (require.main === module) {
  const args = process.argv.slice(2);
  if (args[0] === '--write-previews') writePreviews();
  else if (args[0] === '--check-previews') {
    for (const [name, text] of previews()) assert.ok(read('graph/math/' + name) === text, 'Refresh graph/math/' + name);
  } else console.log(audit(args));
}
