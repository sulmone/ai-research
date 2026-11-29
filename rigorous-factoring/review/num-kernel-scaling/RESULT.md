# Kernel scaling in estimate (6)

**SCALING-CONFIRMED.** The narrow kernel contributes a positive half power of \(X\). Its measured exponent was \(+0.499913\). Squaring the contour factor costs \(X^{-4/5}\). With the paper’s bound (7), the resulting exponent is exactly \(-13/50\). The numerical test covers the kernel and the Plancherel normalization. Bound (7) remains an input.

## Frozen definition and bump choice

“Fix a nonnegative smooth function \(\psi\le1\) supported in \((1,2)\) and bounded below on \([4/3,5/3]\) by a positive constant.” The defining formulas are
\[
 A_a(x)=\frac1{ax}\sum_{\substack{P^+(h)\le y\\h\equiv2\bmod4}}
            \psi\bigl(\log(h/x)/a\bigr),\qquad
 K_a(s)=\int\psi(v)e^{asv}\,dv .
\]
The frozen file gives \(\Delta=X^{-1/4}\) and \(\delta=X^{-1/2}/64\). [Supplement, lines 1681–1688](../../frozen/supplement-r14.tex#L1681)

For the computation, let \(B(z)=\exp[-z^2/(1-z^2)]\) for \(|z|<1\), and zero elsewhere. Choose \(\psi(v)=B((v-3/2)/(3/8))\). Its support is \([9/8,15/8]\), and its minimum on the required inner interval is \(e^{-16/65}>0\). This choice fixes the numerical constant.

## Kernel measurements

At \(\sigma=3/5\), the direct computation evaluated the complex integral for \(K_a\) and integrated its squared modulus in \(q=at\), including both frequency signs. The independent check used adaptive quadrature in \(v\). Fourier Parseval gives
\[
 I(a)=\frac{2\pi}{a}\int\psi(v)^2 e^{2a\sigma v}\,dv,\qquad
 I(a)\sim C/a,\quad C=2\pi\int\psi(v)^2\,dv.
\]
Compact support gives the limit by dominated convergence. Positivity on the inner interval gives \(C>0\) for every allowed bump.

| \(a\) | Direct \(I(a)\) | Parseval \(I(a)\) | \(aI(a)\) |
|---:|---:|---:|---:|
| 0.1 | 27.74319080 | 27.74319080 | 2.77431908 |
| 0.01 | 235.91234767 | 235.91234767 | 2.35912348 |
| 0.001 | 2321.21090162 | 2321.21090162 | 2.32121090 |
| 0.0001 | 23174.53557515 | 23174.53557515 | 2.31745356 |
| 0.00001 | 231707.81601801 | 231707.81601801 | 2.31707816 |
| 0.000001 | 2317040.62381523 | 2317040.62381523 | 2.31704062 |

Ordinary least squares on log values gives \(2.63598282\,a^{-0.98813579}\) over all six widths and \(2.31822331\,a^{-0.99996130}\) over the three smallest. The finite-width exponential in the identity explains the drift. The limiting constant evaluates to \(2.317036453146\). At the prescribed \(\delta\), the five-scale fit gives \(148.478244\,X^{0.49991253}\). Its asymptotic coefficient is \(64C=148.290333\).

The fine frequency grid used \(|q|\le768\), step 0.25 and 1024 midpoint nodes on the bump support. Trapezoidal quadrature integrated in frequency. Halving the cutoff and node count and doubling the step changed every kernel norm by less than \(1.7\times10^{-12}\) relative. Direct and Parseval values on the fine grid agreed within \(4.5\times10^{-16}\) relative. These comparisons are numerical diagnostics.

## Plancherel test in log position

Use a smooth packet centred at \(H=2X\). Set \(b=\delta/8\), \(h=H e^{bz}\), and \(\rho(z)=B(z)/\int B\). Replace the counting measure in the frozen definition by \(dW=h^\sigma\rho(z)\,dz\). The toy uses the same \((ax)^{-1}\) and the same \(\psi(\log(h/x)/a)\). Its transform satisfies
\[
 F(\sigma+it)=\int h^{-\sigma-it}\,dW
   =H^{-it}\int \rho(z)e^{-ibtz}\,dz,\qquad |F|\le1.
\]
The width tracks \(\delta\) so the toy retains frequencies on the narrow kernel’s scale.

Write \(D=A_\delta-A_\Delta\). The inverse Fourier convention in \(u=\log x\) gives the exact identity
\[
 \int_{\mathbb R}|e^{(1-\sigma)u}D(e^u)|^2\,du
 =\frac1{2\pi}\int_{\mathbb R}|F(\sigma+it)(K_\delta-K_\Delta)(\sigma+it)|^2\,dt.
\]
The code constructs each density from \(dW\) in position space. Both windows have disjoint support inside \([X,3X]\) at every tested \(X\). The code checks the endpoints. On the frequency side it retains the complex cross term and integrates it on the long window’s frequency scale.

| \(X\) | \(\int_X^{3X}\lvert D\rvert^2 dx/x\) | Weighted spatial energy | Spectral energy with \(1/(2\pi)\) | Cell energy divided by \(X^{-4/5}I(\delta)/(2\pi)\) |
|---:|---:|---:|---:|---:|
| \(10^3\) | 1.635721842 | 714.270607 | 714.270607 | 0.550035 |
| \(10^4\) | 0.816725344 | 2252.734777 | 2252.734777 | 0.548303 |
| \(10^5\) | 0.408742937 | 7115.699297 | 7115.699297 | 0.547619 |
| \(10^6\) | 0.204729241 | 22489.847418 | 22489.847418 | 0.547312 |
| \(10^7\) | 0.102577454 | 71100.149884 | 71100.149884 | 0.547161 |

Across all five scales the cell energy fits \(13.0316415\,X^{-0.30062112}\), against the predicted power \(-4/5+1/2=-3/10\). The two sides of the weighted identity agree within \(2.0\times10^{-12}\) relative. Changing the position quadrature from 96 to 192 Gauss–Legendre nodes, and refining the frequency grid as above, changed the respective energies by less than \(10^{-10}\) relative.

## Exact exponent and scope

On the cell, \(|x^{s-1}|^2=x^{-4/5}\le X^{-4/5}\). The paper applies Plancherel to its two shifted segments after taking out this factor. Bound (7) supplies \(X^{2/50}\) for the squared modulus of its arithmetic \(F\) on those segments. The sum of the two kernel norms costs \(O(X^{1/2})\), since the long window costs only \(O(X^{1/4})\). Exact fraction arithmetic gives
\[
 2(3/5-1)+2(1/50)+1/2=-40/50+2/50+25/50=-13/50 .
\]
The frozen text uses the weaker \(-1/5\) after combining contour terms. Section 8.1 of the paper states the sharper bound. The test uses the full toy transform. The arithmetic bound, contour errors and prime count lie outside this numerical result. Appendix A gives a separate proof. [Frozen vertical estimate](../../frozen/supplement-r14.tex#L1736) · [Paper §8.1](../../paper-t3/paper.tex) · [Appendix A](../../paper-t3/paper.tex)

## Prior work and library notes

The dedicated estimate-(6) audit and the batch-19 audit already derive the vertical exponent. The batch-19 audit explicitly gives the \(2\pi/a\) identity. This job adds quadrature at six widths and a separate position-space check at five scales. Five other search hits reproduce versions of the paper in committee files. [Dedicated audit](../rb-younis-6/RESULT.md) · [Batch-19 audit](../rb-reviewer-batch19-1129/RESULT.md) · [Search log](unpublished:SEARCH.md)

Library notes: none. The library search returned three other sources. The primary supplement was read locally, and the job restricts writes to this folder.

## Reproduction

Run from this folder. The recorded run used NumPy 2.5.5 and SciPy 1.18.1. The script pins CPUs 78–79 (edit that line on a machine with fewer CPUs), uses one numerical thread, and caps its virtual address space at 4 GiB. Exit status zero means that all numerical checks passed; its output should match measurements.txt.

```sh
python3 -I -B check_scaling.py
```

[Runnable script](check_scaling.py) · [Full measured output](measurements.txt)
