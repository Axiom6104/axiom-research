# Failed approaches and dead ends

Record each failure with the precise obstacle, so that it is not repeated.

## FA-1: rendering arXiv PDFs locally (2026-11-30)
- **What failed:** WebFetch on arXiv PDFs returned undecoded binary. The Read tool could not render the PDFs because `pdftoppm` (poppler) is not installed.
- **Workaround:** use the ar5iv HTML (`ar5iv.labs.arxiv.org/html/<id>`) or arXiv HTML (`arxiv.org/html/<id>`) renderings.
- **Remaining obstacle:** papers without an HTML rendering need either poppler (a Homebrew install, which needs approval) or text pasted in by the supervisor.

## FA-2: brute-force finite checks of C(2ⁿ) = 2n beyond the literature (assessment, not attempted)
- A full table to N costs about N bytes of memory and roughly N^1.3 time with our engine (10⁸ takes 4.6 s and 200 MB). Even 2⁴⁰ would need about 1 TB of memory.
- The literature is already at 2^126 (He 2023). Brute force cannot contribute here, so it is not a direction.
