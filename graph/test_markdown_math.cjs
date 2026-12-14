// Run with node --test graph/test_markdown_math.cjs. Use the dashboard's actual bundled libraries.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const {md, context, check, audit} = require('./github_math.cjs');
const fence = tex => '```math\n' + tex + '\n```';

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

test('all working Markdown renders with the bundled KaTeX and safe GitHub syntax', () => {
  const result = audit([]);
  assert.ok(result.files > 0 && result.distinct > 0);
});
