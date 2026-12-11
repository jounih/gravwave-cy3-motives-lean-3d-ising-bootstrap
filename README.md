# Finite Certificates for Frobenius Nonsplitting and a Scalar Gap

[Read the 12-page manuscript](main.pdf) · [LaTeX source](main.tex) · [Bibliography](references.bib)

A rational splitting must factor at every good prime. A proposed scalar gap must allow cancellation of the identity in crossing. The paper gives a finite witness against each proposal and specifies the analytic inputs for the second.

The arithmetic calculation identifies eight CM banana K3 fibers, compares the full three-loop banana integral with its inhomogeneous Picard–Fuchs solution, and checks both level-14 Euler coefficients at the four-loop banana fiber. For the normalized hypergeometric motive of the dissipative 5PM scattering operator, two irreducible local quartics supply witnesses across all eleven sampled rational slices.

The bootstrap calculation distinguishes an order-13 finite-grid transition at 1.413–1.414 from the conditional all-spin theorem at the exact external dimension 0.5181489. The seventh-order certificate gives a strict scalar bound of 46/25. The checked theorem is AstraIsing1024.scalarGap. Symbolic differentiation supplies its input polynomial without a conformal-block pole approximation. The theorem takes unitarity, the positive radial expansion with its spin and level restrictions, and a finite consequence of differentiated crossing as inputs.

## Replay the paper

Run from this directory inside the standalone release.

```sh
python3 -B verify_paper.py
```

The verifier authenticates the result files and engine sources against [the SHA-256 manifest](sources.sha256). It compiles the [native counter](rkc/gravwave_banana_frobenius_1018.c), compares every small-prime bin with independent enumeration, reconstructs the level-14 product, and refactors all 241 scattering quartics over the rationals. It checks all eleven rational period enclosures, regenerates the seventh-order functional and its Lean polynomial declarations, and reconstructs every table row and column label from the authenticated records and the table schema.

It compiles the [cubic certificate](lean/AstraGravWaveAndBootstrap1018.lean) and [mixed-derivative certificate](lean/AstraIsingMixed1024.lean) separately, in a temporary directory, with warnings treated as errors. Each module imports only Init. Each compiled module undergoes a separate leanchecker --fresh replay. The mixed-derivative module checks the real-domain sign argument algebraically over a linearly ordered commutative ring. The analytic identification of the radial expansion and its convergence is described on pages 9–11.

Finally the verifier regenerates [the trace plot](figures/traces.pdf) and [the bootstrap plot](figures/ising.pdf), builds the manuscript with BibTeX, checks the final logs and page count, and compares all three PDFs byte for byte. The PARI/GP timings are the original recorded CPU measurements. The full banana integral comparison uses the two archived independent evaluations. The verifier does not time PARI/GP or repeat the Bessel quadrature.

## Build

The verified environment used Python 3.12, SymPy 1.14.0, Matplotlib 3.10.9, a C11 compiler with unsigned 128-bit integers, Lean 4.36.0 via elan, latexmk 4.87, pdfTeX 1.40.29 (TeX Live 2026), BibTeX and Poppler pdfinfo. Matching the PDF bytes also depends on the TeX fonts and Matplotlib font backend. All proof checks and plots run on CPU.

```sh
python3 -B generate_figures.py
SOURCE_DATE_EPOCH=1760000000 latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
python3 -B verify_paper.py
```

The figure generator reads the same pinned files as the verifier. Figure 1 maps local quartic factorizations at good primes, with the known banana split as a control. Table 2 gives the coefficients that actually obstruct splitting. Figure 2 uses separate scales for the kink and the two certified ceilings.

The authenticated measurement records are JSON text stored with a .txt suffix. Their bytes and SHA-256 hashes match the original measurements.
