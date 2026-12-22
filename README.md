# Fourteen directions for graphs of girth at least five

[![Verify the article package](https://github.com/king-tero/fourteen-directions-girth-five/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/fourteen-directions-girth-five/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25542343.svg)](https://doi.org/10.5281/zenodo.25542343)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25542343`](https://doi.org/10.5281/zenodo.25542343) · **certXiv:** [certxiv:2612.00170](https://certxiv.org/abs/certxiv:2612.00170)

[Article](directions.pdf) · [Source](directions.tex) · [Verification guide](validation/README.md)

How many edges can a graph have if it has no triangle and no four-cycle? Write $f(n)$ for this maximum on $n$ vertices and $z(n,C_4)$ for the corresponding bipartite maximum.

For every positive integer $m$, the construction with $q=169^m$ gives

$$
 n=329q^2/169,\qquad e=27460q^3/169^2,\qquad
 \frac{e}{(n/2)^{3/2}}=\sqrt{\frac{6032412800}{6018307841}}=1.00117115\ldots .
$$

The first graph has **55,601 vertices and 4,640,740 edges**. This gives the same lower bound for the limit superior of $f(n)/z(n,C_4)$. Successive orders differ by a factor of 28,561. The factor exceeds the one implied for the limit superior by [Nagy's theorem](https://arxiv.org/abs/2612.27630v1). His lower bound holds up to a vanishing error at every sufficiently large order. The new subsequence leaves that guarantee unchanged.

The matchings are based on [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2611.00749v1). We partition the nonzero labels in the plane over the field of 13 elements by the fourteen lines through the origin. On each line 30 of 36 potential pairs of labels give extra matchings. The last section proves optimality within the specified class of prime-field deletion sets and projective directions. The unrestricted extremal constant remains open.

## Verification

From a clean copy, run

```sh
sha256sum --strict -c SHA256SUMS
python3 -BO check.py
python3 -BO validation/map.py
```

The finite comparison prints `5621 [(13, 2, 9, 0, 30)]`. The tuple gives the sole tie in the numerical bounds. The independent Lean proof also checks the infinite range.

| Result | Lean declaration |
| --- | --- |
| Exact counts and both cycle exclusions | [GirFive.family](lean/Affine/Family.lean) |
| Comparison with all bipartite graphs of the same order having no four-cycle | [GirFive.comparison](lean/Affine/Comparison.lean) |
| Pollard's inequality over a prime field | [GirFive.pollard](lean/Affine/Pollard.lean) |
| Optimal ratio and necessary conditions for equality in the counting formula | [GirFive.all_directions](lean/Affine/Average.lean) |

The [verification guide](validation/README.md) distinguishes the finite quantified statements from the limiting interpretation and explains how to replay the 40 proof targets. The [map of claims](validation/claims.json) links 20 selected statements to exact excerpts of the article.

## Building the article

Run `pdflatex -no-shell-escape -halt-on-error directions.tex` twice. The reference list is part of the source.

## Disclosure and license

AI assisted with the construction, proofs, mathematical exposition, formalization and verification. The repository is distributed under the [Apache License 2.0](LICENSE).
