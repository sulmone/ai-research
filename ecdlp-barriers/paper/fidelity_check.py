#!/usr/bin/env python3
"""Mechanical fidelity check: the reviewed Markdown note against the LaTeX paper.

Usage (from the project root):
    python3 paper/fidelity_check.py [review/note.md] [paper/paper.tex]

Both files are reduced to the sequence of words a reader sees:
  - Markdown: heading marks, emphasis marks, code backticks, list and quote markers,
    table pipes, horizontal rules and images are removed; link text is kept, link
    targets are dropped.
  - LaTeX: the preamble is dropped except title, author, \\thanks and date; markup
    commands are removed and their text arguments kept; theorem, proof, section and
    figure environments are replaced by the heading text LaTeX prints for them
    ("Lemma 2.1 (name).", "Proof.", "2.1 Title", "Figure 1."); \\ref{thm:X} and
    \\ref{sec:X} become X; \\cite[o]{k} becomes [k, o]; \\bibliography{refs} is
    replaced by the `display` fields of refs.bib (what keylabel.bst prints);
    LaTeX spellings of characters (--, ``'', \\S, \\"o, ~, \\_) become the Unicode
    characters of the note.
  - Math ($...$, $$...$$, \\[...\\]) becomes one token per formula with all
    whitespace removed, so formulas are compared character for character.
The two word sequences are then diffed with difflib, and every differing hunk is
printed. Standard library only.

If paper/paper.aux exists (after a build), the script also checks that every
label thm:X, sec:X and fig:X is printed by LaTeX with the number X.
"""
import difflib
import os
import re
import sys

MATH_OPEN, MATH_CLOSE = "\u27e6", "\u27e7"


def mathtok(content):
    content = content.replace("\\allowbreak", "")
    return " " + MATH_OPEN + re.sub(r"\s+", "", content) + MATH_CLOSE + " "


def protect(text, patterns):
    """Replace matches of the patterns by placeholders; return text and table."""
    table = []

    def sub(m):
        table.append(m)
        return "\x00%d\x00" % (len(table) - 1)

    for pat in patterns:
        text = re.sub(pat, sub, text, flags=re.S)
    return text, table


def restore(text, table, fn):
    while "\x00" in text:
        text = re.sub(r"\x00(\d+)\x00", lambda m: fn(table[int(m.group(1))]), text)
    return text


# --------------------------------------------------------------------------- Markdown
def md_words(src):
    lines = []
    for l in src.split("\n"):
        if l.strip() == "---":
            continue
        l = re.sub(r"^>\s?", "", l)
        heading = re.match(r"^#+\s+", l)
        l = re.sub(r"^#+\s+", "", l)
        if l.lstrip().startswith("|"):
            if re.match(r"^\s*\|[-|: ]+\|\s*$", l):
                continue
            l = re.sub(r"^\s*\|\s*|\s*\|\s*$", " ", l)
            l = l.replace(" | ", " ")
        if not heading:
            l = re.sub(r"^\s*([-*]|\d+\.)\s+", "", l)
        lines.append(l)
    t = "\n".join(lines)
    t, tab = protect(t, [r"\$\$(.*?)\$\$", r"\$([^$]+?)\$", r"`([^`]*)`"])
    t = re.sub(r"!\[[^\]]*\]\([^)]*\)", " ", t)            # images
    t = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", t)          # links: keep text
    t = t.replace("**", "").replace("*", "")
    t = restore(t, tab, lambda m: mathtok(m.group(1)) if m.group(0).startswith("$") else m.group(1))
    return t.split()


# --------------------------------------------------------------------------- LaTeX
def braced(s, i):
    """s[i] == '{'; return (content, index after the closing brace)."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "{" and (j == 0 or s[j - 1] != "\\"):
            depth += 1
        elif s[j] == "}" and s[j - 1] != "\\":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
    raise ValueError("unbalanced braces at %d" % i)


def arg(s, cmd):
    i = s.index(cmd) + len(cmd)
    return braced(s, i)[0]


def bib_text(path):
    src = open(path, encoding="utf-8").read()
    out = []
    for m in re.finditer(r"@(\w+)\{([^,\s]+),", src):
        kind, key = m.group(1).lower(), m.group(2)
        d = src.index("display", m.end())
        content, _ = braced(src, src.index("{", d))
        out.append(content if kind == "heading" else "[%s] %s" % (key, content))
    return "References " + " ".join(out)


THM = {"theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition", "corollary": "Corollary"}


def tex_words(src, bibpath):
    pre, body = src.split("\\begin{document}", 1)
    body = body.split("\\end{document}", 1)[0]
    title = arg(pre, "\\title")
    author = arg(pre, "\\author")
    thanks = arg(author, "\\thanks")
    name = author[: author.index("\\thanks")]
    date = arg(pre, "\\date")
    t = " ".join([title, name, thanks, date]) + "\n" + body
    t = t.replace("\\bibliography{refs}", bib_text(bibpath))
    # characters written as math or accents in the paper, as Unicode in the note
    t = t.replace("$-$", "\u2212").replace("$'$", "\u2032")
    t = t.replace('\\"o', "\u00f6").replace("\\'a", "\u00e1")
    t, tab = protect(t, [r"\\\[(.*?)\\\]", r"(?<!\\)\$([^$]+?)\$"])
    # theorem-like environments: print their heading as LaTeX does
    def thm(m):
        env, opt, num = m.group(1), m.group(2), m.group(3)
        if opt is not None:
            opt = opt[1:-1] if opt.startswith("{") and opt.endswith("}") else opt
            return " %s %s (%s). " % (THM[env], num, opt)
        return " %s %s. " % (THM[env], num)
    t = re.sub(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[(\{.*?\}|[^\]]*)\])?\\label\{thm:([^}]*)\}", thm, t)
    t = re.sub(r"\\end\{(theorem|lemma|proposition|corollary)\}", " ", t)
    t = re.sub(r"\\begin\{proof\}\[([^\]]*)\]", r" \1. ", t)
    t = t.replace("\\begin{proof}", " Proof. ")
    t = t.replace("\\qedhere", " \x01 ").replace("\\end{proof}", " \x02 ")
    # a proof ends with one square: the \qedhere one if present, else the \end{proof} one
    t = re.sub(r"\x01(.*?)\x02", lambda m: m.group(1) + " \x03 ", t, flags=re.S)
    t = t.replace("\x02", " \x03 ")
    t = t.replace("\\begin{abstract}", " Abstract ")
    # sectioning: the note writes "2. Title" for sections, "2.1 Title" for subsections
    t = re.sub(r"\\section\{([^}]*)\}\\label\{sec:([0-9]+)\}", r" \2. \1 ", t)
    t = re.sub(r"\\section\{([^}]*)\}\\label\{sec:([A-Z])\}", r" Appendix \2. \1 ", t)
    t = re.sub(r"\\subsection\{([^}]*)\}\\label\{sec:([0-9.]+)\}", r" \2 \1 ", t)
    # figure
    t = re.sub(r"\\includegraphics(\[[^\]]*\])?\{[^}]*\}", " ", t)
    t = t.replace("\\caption{", "Figure 1. {")
    # references and citations
    t = re.sub(r"\\ref\{(?:thm|sec|fig):([^}]*)\}", r"\1", t)
    t = re.sub(r"\\cite\[([^\]]*)\]\{([^}]*)\}", lambda m: "[%s, %s]" % (m.group(2).replace(",", ", "), m.group(1)), t)
    t = re.sub(r"\\cite\{([^}]*)\}", lambda m: "[%s]" % m.group(1).replace(",", ", "), t)
    # drop markup without text
    t = re.sub(r"\\(label|bibliographystyle|setlist|urlstyle)\{[^}]*\}", " ", t)
    t = re.sub(r"\\(begin|end)\{[a-z]+\}(\{@\{\}[^\n]*?@\{\}\})?(\[[^\]]*\])?", " ", t)
    t = re.sub(r"\\(maketitle|nocite\{\*\}|centering|small|toprule|midrule|bottomrule|appendix|raggedright|sloppy|item)(?![a-zA-Z])", " ", t)
    t = t.replace("\\\\", " ").replace("&", " ").replace("\\ &", "&")
    # commands whose argument is text
    for _ in range(5):
        t = re.sub(r"\\href\{[^}]*\}\{", "{", t)
        t = re.sub(r"\\(textbf|emph|texttt|path|url|nolinkurl)\{", "{", t)
    # character spellings
    t = t.replace("\\S{}", "\u00a7").replace("\\S", "\u00a7")
    t = t.replace("\\textasciicircum{}", "^").replace("\\#", "#").replace("\\_", "_").replace("\\%", "%")
    t = t.replace("``", '"').replace("''", '"').replace("--", "\u2013").replace("~", " ")
    t = re.sub(r"(?<!\\)[{}]", "", t)
    t = restore(t, tab, lambda m: mathtok(m.group(1)))
    t = t.replace("\x03", mathtok("\\square"))
    return t.split()


# --------------------------------------------------------------------------- labels
def check_aux(aux):
    bad = []
    n = 0
    for m in re.finditer(r"\\newlabel\{((?:thm|sec|fig):[^}]*)\}\{\{([^}]*)\}", open(aux, encoding="utf-8").read()):
        n += 1
        want = m.group(1).split(":", 1)[1]
        if m.group(2) != want:
            bad.append("%s printed as %s" % (m.group(1), m.group(2)))
    return n, bad


def main():
    note = sys.argv[1] if len(sys.argv) > 1 else "review/note.md"
    tex = sys.argv[2] if len(sys.argv) > 2 else "paper/paper.tex"
    bib = os.path.join(os.path.dirname(tex), "refs.bib")
    a = md_words(open(note, encoding="utf-8").read())
    b = tex_words(open(tex, encoding="utf-8").read(), bib)
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    hunks = [op for op in sm.get_opcodes() if op[0] != "equal"]
    print("note words: %d; paper words: %d; matching words: %d" % (len(a), len(b), sum(op[2] - op[1] for op in sm.get_opcodes() if op[0] == "equal")))
    for k, (tag, i1, i2, j1, j2) in enumerate(hunks, 1):
        ctx = " ".join(a[max(0, i1 - 6):i1])
        print("\n[%d] %s, after: ...%s" % (k, tag, ctx))
        print("   note : %s" % " ".join(a[i1:i2]))
        print("   paper: %s" % " ".join(b[j1:j2]))
    print("\n%d differing hunks" % len(hunks))
    aux = os.path.splitext(tex)[0] + ".aux"
    if os.path.exists(aux):
        n, bad = check_aux(aux)
        print("label check (%s): %d labels, %d printed with a different number%s" % (aux, n, len(bad), "".join("\n   " + x for x in bad)))
    else:
        print("label check skipped: %s not found (build the paper first)" % aux)


if __name__ == "__main__":
    main()
