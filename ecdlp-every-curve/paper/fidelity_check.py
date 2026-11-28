#!/usr/bin/env python3
"""Mechanical fidelity check: the words of the reviewed Markdown note against the words of paper.tex.

Usage (from the project root):
    python3 paper/fidelity_check.py [review/note.md] [paper/paper.tex] [paper/refs.bib]

Method.
  1. Markdown: drop heading marks and the section numbers in headings (LaTeX numbers sections itself),
     drop list markers ("-", "1."), keep the text of links, drop the URL targets.
  2. LaTeX: take the document body; expand the preamble's argument-free \\newcommand macros; turn
     theorem environments with labels like lem:4.3 into "Lemma 4.3 <optional note>"; turn \\ref{x:N}
     into N and \\cite[opt]{KEY} into "KEY opt"; keep the text of \\href, drop labels, environment names,
     table column specifications and all other commands.
  3. Both: map math symbols to one common word (the Unicode sign and its LaTeX command give the
     same word, e.g. "≤" and "\\le" give "le"; + = < > and the minus sign also count), then keep only
     runs of letters and runs of digits. Other punctuation, spacing, $, braces, ^ and _ do not count.
  4. Diff the two word sequences (difflib) and print every difference with context.
  5. References: compare each "[KEY] ..." line of the note with the author, title and note fields of
     the refs.bib entry KEY, and the note's order of references with the \\nocite order in paper.tex.
  6. Numbering: if paper.aux exists (after a build), check that every label named <kind>:<number>
     was printed with that number, so that "Lemma 4.3" in the note is Lemma 4.3 in the PDF.
Exit status 0 always; the report lists what differs. Python 3 standard library only.
"""
import difflib
import os
import re
import sys

UNI = {
    '≤': ' le ', '≥': ' ge ', '≠': ' ne ', '∈': ' in ', '∉': ' notin ', '≡': ' equiv ', '≢': ' nequiv ',
    '≅': ' cong ', '≈': ' approx ', '→': ' to ', '↦': ' mapsto ', '⇒': ' implies ', '⇔': ' iff ',
    '×': ' times ', '∖': ' setminus ', '∩': ' cap ', '⊆': ' subseteq ', '∤': ' nmid ', '√': ' sqrt ',
    '∞': ' infty ', '±': ' pm ', '⋆': ' star ', 'Σ': ' sum ', '∑': ' sum ', '∏': ' prod ', '∥': ' parallel ',
    'ℓ': ' ell ', 'α': ' alpha ', 'β': ' beta ', 'γ': ' gamma ', 'δ': ' delta ', 'ε': ' epsilon ',
    'ζ': ' zeta ', 'θ': ' theta ', 'ι': ' iota ', 'κ': ' kappa ', 'λ': ' lambda ', 'μ': ' mu ', 'π': ' pi ',
    'ρ': ' rho ', 'σ': ' sigma ', 'τ': ' tau ', 'χ': ' chi ', 'ψ': ' psi ', 'ω': ' omega ', 'φ': ' phi ',
    'Λ': ' Lambda ', 'Δ': ' Delta ', 'Θ': ' Theta ', 'Ψ': ' Psi ', 'Ω': ' Omega ', 'Γ': ' Gamma ',
    'ᵀ': ' T ', '𝒩': 'N', '𝒯': 'T', '𝓛': 'L', 'ȳ': 'y', '\u0302': '', '\u0304': '',
    '⁰': '0', '¹': '1', '²': '2', '³': '3', '⁴': '4', '⁵': '5', '⁶': '6', '⁷': '7', '⁸': '8', '⁹': '9',
    '+': ' plus ', '=': ' eq ', '<': ' lt ', '>': ' gt ', '−': ' minus ',
    '⁺': ' plus ', '⁻': ' minus ', '₀': '0', '₁': '1', '₂': '2', '₃': '3', '₄': '4',
}
TEXCMD = {
    'le': 'le', 'leq': 'le', 'ge': 'ge', 'geq': 'ge', 'ne': 'ne', 'neq': 'ne', 'in': 'in', 'notin': 'notin',
    'equiv': 'equiv', 'cong': 'cong', 'approx': 'approx', 'to': 'to', 'rightarrow': 'to', 'mapsto': 'mapsto',
    'Rightarrow': 'implies', 'implies': 'implies', 'Leftrightarrow': 'iff', 'iff': 'iff', 'times': 'times',
    'setminus': 'setminus', 'cap': 'cap', 'subseteq': 'subseteq', 'nmid': 'nmid', 'sqrt': 'sqrt',
    'infty': 'infty', 'pm': 'pm', 'star': 'star', 'sum': 'sum', 'prod': 'prod', 'parallel': 'parallel',
    'ell': 'ell', 'varepsilon': 'epsilon', 'epsilon': 'epsilon', 'varphi': 'phi',
    'log': 'log', 'ln': 'ln', 'gcd': 'gcd', 'Pr': 'Pr', 'min': 'min', 'max': 'max', 'deg': 'deg', 'exp': 'exp',
    'pmod': 'mod', 'bmod': 'mod', 'liminf': 'lim inf', 'coloneqq': 'eq',
}
for g in ('alpha beta gamma delta zeta theta iota kappa lambda mu pi rho sigma tau chi psi omega phi '
          'Lambda Delta Theta Psi Omega Gamma').split():
    TEXCMD[g] = g
ENV_NAMES = {'theorem': 'Theorem', 'lemma': 'Lemma', 'proposition': 'Proposition',
             'corollary': 'Corollary', 'remark': 'Remark'}
TOKEN = re.compile(r'[A-Za-zÀ-ÖØ-öø-ÿ]+|[0-9]+')


def words(text):
    for k, v in UNI.items():
        text = text.replace(k, v)
    return TOKEN.findall(text)


# ---------------------------------------------------------------- Markdown

def md_split(md):
    """Return (body text, {key: reference text}, [keys in order])."""
    body, refs, order, in_refs = [], {}, [], False
    for line in md.split('\n'):
        if re.match(r'^##\s+References\s*$', line):
            in_refs = True
            continue
        if in_refs and line.startswith('#'):
            in_refs = False
        if in_refs:
            m = re.match(r'^- \[(\w+)\]\s*(.*)$', line)
            if m:
                refs[m.group(1)] = m.group(2)
                order.append(m.group(1))
                continue
        body.append(line)
    return '\n'.join(body), refs, order


def md_clean(text):
    out = []
    for line in text.split('\n'):
        line = re.sub(r'^#+\s+(\d+(\.\d+)*\.?\s+)?', '', line)      # heading marks and numbers
        line = re.sub(r'^\s*>\s?', '', line)                          # block quote
        line = re.sub(r'^\s*(\d+\.|[-*])\s+', '', line)               # list markers
        out.append(line)
    text = '\n'.join(out)
    text = re.sub(r'\[([^\]]*)\]\(([^)\s]*)\)', r'\1', text)        # links (no space in target): keep the text
    text = text.replace('{-', '{−')                                   # ASCII minus in exponents (^{-1})
    return text


# ---------------------------------------------------------------- LaTeX

def group(s, i):
    """s[i] == '{': return (content, index after the matching '}')."""
    assert s[i] == '{', s[i:i + 30]
    depth, j = 0, i
    while j < len(s):
        if s[j] == '\\':
            j += 2
            continue
        if s[j] == '{':
            depth += 1
        elif s[j] == '}':
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ValueError('unbalanced braces near: ' + s[i:i + 60])


def replace_cmd(s, cmd, fn, nargs):
    """Replace every \\cmd{a1}...{an} (an optional [..] first is passed as opt) by fn(opt, args)."""
    pat = re.compile(r'\\' + re.escape(cmd) + r'(?![A-Za-z])\s*')
    out, pos = [], 0
    while True:
        m = pat.search(s, pos)
        if not m:
            out.append(s[pos:])
            return ''.join(out)
        out.append(s[pos:m.start()])
        j, opt = m.end(), None
        if j < len(s) and s[j] == '[':
            k = s.index(']', j)
            opt, j = s[j + 1:k], k + 1
        args = []
        for _ in range(nargs):
            while s[j] == ' ':
                j += 1
            a, j = group(s, j)
            args.append(a)
        out.append(fn(opt, args))
        pos = j


def tex_macros(preamble):
    macros = {}
    for m in re.finditer(r'\\newcommand\{\\([A-Za-z]+)\}\{', preamble):
        body, _ = group(preamble, m.end() - 1)
        macros[m.group(1)] = body
    return macros


def tex_clean(tex, macros):
    tex = re.sub(r'(?<!\\)%.*', '', tex)
    for _ in range(2):
        for name, body in macros.items():
            tex = re.sub(r'\\' + name + r'(?![A-Za-z])', lambda m: body, tex)
    # a hyphen inside math is a minus sign; outside math it joins words and does not count
    tex = re.sub(r'\$[^$]*\$|\\\[.*?\\\]', lambda m: m.group(0).replace('-', '−'), tex, flags=re.S)
    envs = '|'.join(ENV_NAMES)
    tex = re.sub(r'\\begin\{(' + envs + r')\}(?:\[(.*?)\])?\\label\{[a-z]+:([0-9.]+)\}',
                 lambda m: ' %s %s %s ' % (ENV_NAMES[m.group(1)], m.group(3), m.group(2) or ''), tex, flags=re.S)
    tex = re.sub(r'\\begin\{proof\}\[(.*?)\]', r' \1 ', tex, flags=re.S)
    tex = tex.replace('\\begin{proof}', ' Proof ')
    tex = tex.replace('\\not\\equiv', ' nequiv ')
    tex = replace_cmd(tex, 'label', lambda o, a: '', 1)
    tex = replace_cmd(tex, 'ref', lambda o, a: ' ' + a[0].split(':', 1)[-1] + ' ', 1)
    tex = replace_cmd(tex, 'cite', lambda o, a: ' ' + a[0].replace(',', ' ') + ' ' + (o or '') + ' ', 1)
    tex = replace_cmd(tex, 'nocite', lambda o, a: '', 1)
    tex = replace_cmd(tex, 'href', lambda o, a: ' ' + a[1] + ' ', 2)
    tex = replace_cmd(tex, 'url', lambda o, a: ' ' + a[0] + ' ', 1)
    tex = replace_cmd(tex, 'texorpdfstring', lambda o, a: a[0], 2)
    for c, n in (('setcounter', 2), ('bibliographystyle', 1), ('bibliography', 1), ('vspace', 1),
                 ('includegraphics', 1), ('setlength', 2)):
        tex = replace_cmd(tex, c, lambda o, a: ' ', n)
    tex = re.sub(r'\\def\\[A-Za-z]+', ' ', tex)
    for env in ('longtable', 'tabular'):
        tex = replace_cmd(tex, 'begin{%s}' % env, lambda o, a: ' ', 1)
    tex = re.sub(r'\\(begin|end)\{[A-Za-z*]+\}(\[[^\]]*\])?', ' ', tex)
    tex = re.sub(r'\\([A-Za-z]+)(?![A-Za-z])', lambda m: ' %s ' % TEXCMD[m.group(1)]
                 if m.group(1) in TEXCMD else m.group(0), tex)
    # accents: the letter stays glued to a preceding letter (gP-hat), as in the Unicode text;
    # after a command (\\mid\\bar{y}) a space keeps the command name intact
    accent = lambda m: (m.group(1) + ' ' if m.group(1) else '') + m.group(3)
    tex = re.sub(r'(\\[A-Za-z]+)?\\(hat|bar|tilde)\{([A-Za-z])\}', accent, tex)
    tex = re.sub(r'(\\[A-Za-z]+)?\\(hat|bar|tilde)\s+([A-Za-z])', accent, tex)
    tex = re.sub(r'\\[A-Za-z]+\*?', ' ', tex)
    tex = re.sub(r'\\[^A-Za-z]', ' ', tex)
    tex = tex.replace('{', ' ').replace('}', ' ').replace('~', ' ')
    return tex


def bib_entries(bib):
    entries = {}
    for m in re.finditer(r'@(\w+)\{(\w+),', bib):
        start = m.end()
        body, _ = group(bib, m.start() + len(m.group(1)) + 1)
        fields = {}
        for f in re.finditer(r'(\w+)\s*=\s*\{', body):
            val, _ = group(body, f.end() - 1)
            fields[f.group(1).lower()] = val
        entries[m.group(2)] = fields
    return entries


# ---------------------------------------------------------------- report

def show_diff(a, b, label_a, label_b, ctx=6):
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    hunks = [op for op in sm.get_opcodes() if op[0] != 'equal']
    for n, (tag, i1, i2, j1, j2) in enumerate(hunks, 1):
        before = ' '.join(a[max(0, i1 - ctx):i1])
        after = ' '.join(a[i2:i2 + ctx])
        print(f'  [{n}] {tag}: ...{before} | {label_a}: "{" ".join(a[i1:i2])}" -> {label_b}: "{" ".join(b[j1:j2])}" | {after}...')
    return len(hunks)


def main():
    note = sys.argv[1] if len(sys.argv) > 1 else 'review/note.md'
    texf = sys.argv[2] if len(sys.argv) > 2 else 'paper/paper.tex'
    bibf = sys.argv[3] if len(sys.argv) > 3 else os.path.join(os.path.dirname(texf), 'refs.bib')
    md = open(note, encoding='utf-8').read()
    tex = open(texf, encoding='utf-8').read()
    pre, body = tex.split('\\begin{document}', 1)
    body = body.split('\\end{document}', 1)[0]
    macros = tex_macros(pre)

    md_body, md_refs, md_order = md_split(md)
    a = words(md_clean(md_body))
    b = words(tex_clean(body, macros))
    print(f'Body: note.md {len(a)} words, paper.tex {len(b)} words')
    nb = show_diff(a, b, 'note', 'tex')
    print(f'Body difference hunks: {nb}')

    entries = bib_entries(open(bibf, encoding='utf-8').read())
    nocite = re.search(r'\\nocite\{([^}]*)\}', body)
    tex_order = [k.strip() for k in nocite.group(1).split(',')] if nocite else []
    print(f'Reference order: note {md_order}')
    print(f'                 tex  {tex_order}  -> {"same" if md_order == tex_order else "DIFFERENT"}')
    nr = 0
    for key in md_order:
        if key not in entries:
            print(f'  [{key}] MISSING from refs.bib')
            nr += 1
            continue
        f = entries[key]
        bib_text = ' '.join(f.get(x, '') for x in ('author', 'title', 'howpublished', 'note'))
        ra, rb = words(md_clean(md_refs[key])), words(tex_clean(bib_text, macros))
        if ra != rb:
            print(f'  reference [{key}]:')
            nr += show_diff(ra, rb, 'note', 'bib')
    extra = sorted(set(entries) - set(md_order))
    if extra:
        print(f'  refs.bib entries not in the note: {extra}')
        nr += len(extra)
    print(f'Reference difference hunks: {nr}')

    aux = os.path.splitext(texf)[0] + '.aux'
    if os.path.exists(aux):
        bad, n = [], 0
        for m in re.finditer(r'\\newlabel\{([a-z]+):([0-9.]+)\}\{\{([^}]*)\}', open(aux, encoding='utf-8').read()):
            n += 1
            if m.group(2) != m.group(3):
                bad.append(f'{m.group(1)}:{m.group(2)} printed as {m.group(3)}')
        print(f'Numbering: {n} labels checked against paper.aux; mismatches: {bad if bad else "none"}')
    else:
        print('Numbering: paper.aux not present (build first to check printed numbers)')


if __name__ == '__main__':
    main()
