// Run with node --test graph/test_markdown_math.cjs. Use the dashboard's actual bundled libraries.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const {md, context, check, audit, archivePack} = require('./github_math.cjs');
const fence = tex => '```math\n' + tex + '\n```';

test('the bundled highlighter preserves source text and recognizes evidence languages', () => {
  for (const [language, source, token] of [
    ['py', 'def check(x):\r\n    return x < 2 and x > 0\r\n', 'keyword'],
    ['lean', '/-! Doc /- nested -/ -/\ntheorem eq (α : Nat) : α = α := by rfl\n', 'title'],
    ['cpp', '#include <vector>\n', 'meta'],
    ['json', '{"text": "<img src=x> & $x$"}', 'attr'],
    ['tsv', 'cold\thot\n1\t2.5\n', 'number'],
    ['sh', 'echo "$x"', 'variable']
  ]) {
    const html = context.highlightCode(source, language);
    assert.ok(html.includes('hljs-' + token), language);
    const escaped = html.replace(/<\/?span\b[^>]*>/g, '');
    assert.equal(escaped, md.utils.escapeHtml(source).replace(/\r/g, '&#13;'), language);
  }
  assert.equal(context.highlightCode('<tag>', 'unknown'), '');
});

test('only labeled code fences get syntax colors alongside Markdown and TeX', () => {
  const rendered = md.render([
    '**Proof** with $x$ and `$x$`.', fence('x^2'),
    '```python\nprint("$x$ <script>")\n```',
    '```lean\n#check Nat\n```',
    '```unknown\n$y$ <b>\n```', '```\nreturn x\n```'
  ].join('\n\n'));
  assert.match(rendered, /<strong>Proof<\/strong>/);
  assert.equal((rendered.match(/data-tex/g) || []).length, 2);
  assert.ok(rendered.includes('<code>$x$</code>'));
  assert.match(rendered, /language-python"><span class="hljs-built_in">print/);
  assert.ok(rendered.includes('$x$ &lt;script&gt;'));
  assert.match(rendered, /language-lean"><span class="hljs-built_in">#check/);
  assert.ok(rendered.includes('<code class="language-unknown">$y$ &lt;b&gt;\n</code>'));
  assert.ok(rendered.includes('<pre><code>return x\n</code></pre>'));
});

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

test('GitHub and the dashboard preserve operators, comparisons and printed equation numbers', () => {
  const inline = '$' + String.fromCharCode(96);
  const op = '\\mathop{\\mathrm{span}}\\nolimits\\{x_i\\}';
  const eq = 'M_{d+e}(R)\\cap P_d=I(Y)\\cap P_d\\qquad (1)';
  const src = inline + op + String.fromCharCode(96) + '$th\n\n' + fence(eq);
  assert.equal(check('example.md', src), 2);
  assert.ok(md.render(src).includes('<span data-tex>' + op + '</span>'));
  assert.ok(md.render(src).includes('<div data-tex>' + eq + '\n</div>'));
  for (const invalid of ['\\operatorname{span}(F)', 'x\\tag{1}', 'a<b', 'A[i]>0', 'a+\\noSuchCommand']) {
    assert.throws(() => check('example.md', fence(invalid)), /example\.md:1/);
  }
  for (const end of ['\\', '\\\\']) {
    assert.throws(() => check('example.md', fence('a' + end + '\nb')), /at the end of a line/);
  }
  assert.equal(check('example.md', fence('\\begin{aligned}a&=b\\\\[0pt]\nc&=d\\end{aligned}')), 1);
  const nested = '* With $a$\n' + fence('b').replace(/^/gm, '  ');
  assert.throws(() => check('example.md', nested), /column one/);
  assert.equal(check('example.md', '* With $a$\n' + fence('b')), 2);
  for (const invalid of ['$x$th', 'rank-$n$', '$x\\#y$', '\\(x\\)', '$$\nx\n$$',
    '* List introduction\n\\[\nx\n\\]', '| A | B |\n|---|---|\n| \\(s=|e|\\) | ok |']) {
    assert.throws(() => check('example.md', invalid), /example\.md:/);
  }
  assert.equal(check('example.md', 'Shown in code ' + String.fromCharCode(96) + '\\operatorname{rank}' + String.fromCharCode(96)), 0);
});

test('historical dashboard corrections preserve labels, arguments and line numbers', () => {
  const oldTeX = '\\texttt{mask_count} + \\ceil\\log_2 s\\rceil+1';
  const corrected = '\\texttt{mask\\_count} + \\lceil\\log_2 s\\rceil+1';
  assert.equal(context.readableTeX(oldTeX), corrected);
  assert.ok(md.render(fence(oldTeX)).includes(corrected));
  assert.equal(context.readableTeX(corrected), corrected);
  const table = '\\begin{split}u&=1,&v&=2\\end{split}';
  assert.equal(context.readableTeX(table), table.replaceAll('{split}', '{aligned}'));
  assert.equal(context.readableTeX('\\begin{split}u&=1\\end{split}'), '\\begin{split}u&=1\\end{split}');
  for (const [a,b] of [['\\[', '\\]'], ['$$', '$$']]) {
    const raw = '2. Probability\n' + a + '\n  x=1\n' + b + '\n   follows.';
    const src = context.readableMarkdown(raw);
    assert.equal(src.split('\n').length, raw.split('\n').length);
    assert.equal((md.render(src).match(/data-tex/g) || []).length, 1);
    assert.match(md.render(src), /<li>Probability\s*<div data-tex>\s*x=1\s*<\/div>\s*follows\.<\/li>/);
  }
});

test('mark small variables and keep formulas outside GitHub link labels and italics', () => {
  for (const s of ['the sum s_j', 'a power F^j', '2^(1−125m)', 'rank s_{i+j+2}', '| a | b |\n|---|---|\n| x_2 | ok |']) {
    assert.throws(() => check('example.md', s), /as inline math or literal code/);
  }
  assert.equal(check('example.md', 'Use `s_j`, src/x_i.md, a_b_c or https://example.org/t^2.'), 0);
  for (const s of ['[sum $s_j$](note.md)', '*the power $`F^j`$*']) {
    assert.throws(() => check('example.md', s), /link label or italic/);
  }
  assert.equal(check('example.md', '[Sum](note.md) $s_j$ and *the power* $`F^j`$ of $F$.'), 3);
});

test('the archived scalar moment card and its linked paragraph have the same math', () => {
  const {cases, docs} = archivePack('notationpack');
  const frozen = archivePack('docpack');
  const path = 'branches/relative-cyclotomic-roots.md';
  const original = frozen[path];
  const view = context.archiveNotation(original, path, frozen, docs);
  assert.match(original.split('\n')[39], /write s_j for the normalized sum of F\^j/);
  assert.equal(view.split('\n').length, original.split('\n').length);
  assert.equal(cases.passage283.note, view.split('\n')[39]);
  const formulas = md.parseInline(cases.passage283.note, {})[0].children.filter(t => t.type === 'math_inline');
  assert.deepEqual(Array.from(formulas, t => t.content),
    ['F', 's_{j}', 'F^{j}', 's_{j}', 'L', 'q', '2q', 'q', 'q', 'q', 'q', 'q']);
  const edited = original.replace('write s_j for the normalized', 'write t_j for the normalized');
  assert.equal(context.archiveNotation(edited, path, frozen, docs).split('\n')[39], edited.split('\n')[39]);
  for (const [file, lines] of Object.entries(docs)) {
    const src = frozen[file].split('\n');
    for (const [i, changes] of Object.entries(lines)) {
      const line = context.notationLine(src[i], changes);
      assert.notEqual(line, src[i], file + ' line ' + (Number(i)+1));
      assert.ok(!line.includes('\n'));
    }
  }
});

test('all working Markdown renders with the bundled KaTeX and safe GitHub syntax', () => {
  const result = audit([]);
  assert.ok(result.files > 0 && result.distinct > 0);
});
