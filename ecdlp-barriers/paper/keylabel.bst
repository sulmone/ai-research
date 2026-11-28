% keylabel.bst: a minimal BibTeX style for this paper.
% It prints each entry's `display` field verbatim, labelled with its cite key
% (so [BOC] stays [BOC]), in the order of the .bib file when the document
% issues \nocite{*} before any \cite. Entries of type @heading print as
% unlabelled lines. All other fields are ignored.

ENTRY { display } {} {}

FUNCTION {labelled}
{ newline$
  "\bibitem[" cite$ * "]{" * cite$ * "}" * write$ newline$
  display write$ newline$
}

FUNCTION {heading}
{ newline$
  "\item[]" write$ newline$
  display write$ newline$
}

FUNCTION {article} { labelled }
FUNCTION {book} { labelled }
FUNCTION {inproceedings} { labelled }
FUNCTION {incollection} { labelled }
FUNCTION {misc} { labelled }
FUNCTION {techreport} { labelled }
FUNCTION {unpublished} { labelled }
FUNCTION {online} { labelled }
FUNCTION {default.type} { labelled }

READ

FUNCTION {begin.bib}
{ "\begin{thebibliography}{INT-SX}" write$ newline$ }

FUNCTION {end.bib}
{ newline$ "\end{thebibliography}" write$ newline$ }

EXECUTE {begin.bib}
ITERATE {call.type$}
EXECUTE {end.bib}
