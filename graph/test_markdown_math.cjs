// Run with node --test graph/test_markdown_math.cjs. Use the dashboard's actual bundled libraries.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { readFileSync } = require('node:fs');
const { execFileSync } = require('node:child_process');
const path = require('node:path');
const vm = require('node:vm');

const root = path.resolve(__dirname, '..');
const html = readFileSync(path.join(__dirname, 'research-tree.html'), 'utf8');
const context = vm.createContext({});
for (const [, script] of html.matchAll(/<script data-(?:markdown|katex)="(?![^"]*auto-render)[^"]*">([\s\S]*?)<\/script>/g)) {
  vm.runInContext(script, context);
}
const app = html.slice(html.lastIndexOf('<script>') + 8);
const rules = app.slice(app.indexOf('const markdown='), app.indexOf('function sourceHref'));
const md = vm.runInContext('const esc = x => x;\n' + rules + '\nmarkdown', context);

test('GitHub delimiters pass only the original TeX to KaTeX', () => {
  const tex = '2^h\\#\\mathrm{SAT}(F)';
  const wrapped = '$`' + tex + '`$';
  assert.equal(md.render(wrapped), md.render('$' + tex + '$'));
  assert.equal(md.render('```math\n' + tex + '\n```'), md.render('$$\n' + tex + '\n$$'));
  assert.equal(md.render('``' + wrapped + '``'), '<p><code>' + wrapped + '</code></p>\n');
  const sentence = md.render('$x$ then ' + wrapped + ' and ' + wrapped + ' with \\(y\\).');
  assert.equal(sentence, '<p><span data-tex>x</span> then <span data-tex>' + tex +
    '</span> and <span data-tex>' + tex + '</span> with <span data-tex>y</span>.</p>\n');
});

test('tracked Markdown protects literal hash symbols in math on GitHub', () => {
  const files = execFileSync('git', ['ls-files', '-z', '--', '*.md'], { cwd: root, encoding: 'utf8' });
  for (const file of files.split('\0').filter(Boolean)) {
    const src = readFileSync(path.join(root, file), 'utf8');
    if (!src.includes('\\#')) continue;
    const macros = {};
    for (const block of md.parse(src, {})) {
      for (const token of block.children || [block]) {
        const inline = token.type === 'math_inline';
        const fence = token.type === 'fence' && token.info.trim() === 'math';
        if (!inline && !fence && token.type !== 'math_block') continue;
        if (!token.content.includes('\\#')) continue;
        const location = block.map ? file + ':' + (block.map[0] + 1) : file + ' ' + token.content;
        assert.ok(inline ? token.markup === '$`' : fence, location + ' needs GitHub math delimiters');
        assert.doesNotThrow(() => context.katex.renderToString(token.content, {
          displayMode: !inline, macros, strict: 'ignore', throwOnError: true
        }), location);
      }
    }
  }
});
