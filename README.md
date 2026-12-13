# A two-polynomial counterexample to the contractive column-row property

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25150058.svg)](https://doi.org/10.5281/zenodo.25150058)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Preprint

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Formal proof](lean/HartzWitness.lean) · [Source and scope audit](AUDIT.md) · [Exact checks](verification/verify.py)

## Problem source

Michael Hartz, [Every complete Pick space satisfies the column-row property](https://doi.org/10.4310/ACTA.2023.v231.n2.a2), *Acta Mathematica* **231** (2023), 345–386, [Question 5.3, p. 384](https://intlpress.com/site/pub/files/_fulltext/journals/acta/2023/0231/0002/ACTA-2023-0231-0002-a002.pdf#page=40). Here the question refers to the **published** numbering. The journal citation identifies the source of the question, not a publication of this preprint.

## Result

On the unit ball in four complex variables, take the space with kernel $(1-\langle z,w\rangle)^{-231/100}$ and let $p=z_1^2+z_2^2+z_3^2+z_4^2$. The two multipliers $(28p/41,28p^2/41)$ form a contractive column but not a contractive row. Their exact squared norms are

$$
\|C\|^2=\frac{1400331520000}{1400748556581}<1<
\frac{1401890560000}{1400748556581}=\|R\|^2 .
$$

The same unscaled pair $(p,p^2)$ has strictly larger row than column norm in every dimension $d\ge4$ for $(1+\sqrt{13})/2<a<(3+\sqrt{409})/10$. The proof compares adjacent homogeneous blocks: one uses the weight following the peak, the other the larger weight preceding it.

This gives a **negative answer to the universal question**, not a classification of every pair $1<a<d$. It does not dispute the existence of a finite column-row constant.

## What is checked

- Lean proves the normalized counterexample at $d=4$, $a=231/100$ in the weighted coefficient model. The bound applies to arbitrary complex inputs and all finite output sets, not a single cutoff. The same convolution gives the row witness. See [the exact interface](AUDIT.md).
- The paper identifies that model with the analytic kernel space and explains the Hilbert norm interpretation. The open interval and the exact norm formulas are also proved on paper, not in Lean.
- [Direct checks](verification/verify.py) verify all-degree polynomial identities and test 3,404 basis inputs. [Independent checks](verification/gram.py) construct 384 rational Gram matrices from the coefficient maps. The finite tests supplement, rather than prove, the infinite-dimensional estimate.

## Reproduce

From the repository root, with Python 3.10+ (standard library only), Elan and Lake:

~~~sh
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get)
bash verification/replay.sh
~~~

The first setup may download dependencies. The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean 4.33.1 and Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`. The replay builds three modules in order in a fresh temporary directory, compares [15 axiom reports](verification/axioms.txt), and replays both exact Python checks. If the same pinned dependencies are already available on `LEAN_PATH`, use `bash verification/replay.sh --local` to skip dependency setup. Only this latter environment was used for the included local verification record.

For Python alone:

~~~sh
python3 verification/verify.py | diff -u verification/verify.log -
python3 verification/gram.py | diff -u verification/gram.log -
~~~

The paper uses standard LaTeX packages. Rebuild it with two passes of `pdflatex -no-shell-escape -halt-on-error main.tex` in [paper/](paper/). Check the distributed-file hashes before rebuilding: PDF metadata may vary by environment.

## Disclosure

AI assistance was used in developing the proof, preparing the manuscript, writing the formalization, and checking the calculations. The independent calculation uses a separate construction and exact arithmetic; it is not external peer review.

[MIT license](LICENSE) · [Citation metadata](CITATION.cff)
