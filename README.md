# Polynomial-Size Matching-Mimicking Networks

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25444377.svg)](https://doi.org/10.5281/zenodo.25444377)

This repository contains the paper *Polynomial-Size Matching-Mimicking Networks* by Jiashuo Li and its Lean 4 formalization.

[Paper (PDF)](paper/mmn.pdf) · [LaTeX source](paper/mmn.tex) · [SIAM LaTeX macros](https://epubs.siam.org/journal-authors)

[Zenodo preprint (v2.0.0)](https://doi.org/10.5281/zenodo.25444377) · [All versions](https://doi.org/10.5281/zenodo.25444376)

Let $G$ be a finite simple undirected unweighted graph with a labeled terminal set $T$ and internal vertex set $I$. A matching-mimicking network is a graph $H$ on the same terminal labels such that $G[I\cup X]$ has a perfect matching if and only if $H[I_H\cup X]$ does, for every $X\subseteq T$. We study the minimum size of such networks and algorithms for constructing them.

## Main results

For $k=|T|$:

- **Size bounds.** Every graph has a matching-mimicking network on $O((k+1)^4)$ vertices (Theorem 1.1). Some bipartite graphs require $\Omega(k^2)$ internal vertices, even when the mimicking graph is unrestricted (Theorem 1.2).
- **Deterministic constructions.** If every feasible terminal state has size at most $r$, a quartic-size network can be constructed in $L(k,r)\ell^{O(1)}$ bit-time, where $\ell$ is one plus the explicit binary input length and

  $$L(k,r)=\sum_{j=0}^{\min(k,r+2)}\binom{k}{j}.$$

  The same bound holds when a feasible state $Y$ is supplied and every feasible state $X$ satisfies $|X\triangle Y|\le r$. Both constructions use polynomial peak total stack space and do not require $r$ as input. Since $L(k,k)=2^k$ and $L(k,r)=O(\min\{2^k,k^{r+2}\})$ for $k\ge2$, this gives the general single-exponential bound and polynomial time for fixed $r$ (Theorem 1.3).
- **Randomized construction.** A quartic-size network can be constructed in bit-time polynomial in $\ell$ and $\log(1/\delta)$, with probability at least $1-\delta$ of preserving all terminal states simultaneously (Theorem 1.4).

## Formalization

The [main theorem interface](MMN/MainTheorems.lean) states all four paper theorems directly, including the exact size bounds and machine-level construction guarantees. All names below are in the namespace `MMN`.

| Paper | Lean theorem |
| --- | --- |
| Theorem 1.1 — Quartic upper bound | [`polynomial_size_existence`](MMN/MainTheorems.lean#L35) |
| Theorem 1.2 — Quadratic lower bound | [`quadratic_size_lower_bound`](MMN/MainTheorems.lean#L46) |
| Theorem 1.3 — Deterministic construction | [`deterministic_construction`](MMN/MainTheorems.lean#L100) |
| Theorem 1.4 — Randomized polynomial-time construction | [`randomized_construction`](MMN/MainTheorems.lean#L140) |

[Mathematical definitions](MMN/Definitions.lean) · [Specifications](Verification/Specifications.lean) · [Axiom audit](CoreAudit.lean)

In Lean, `Vertex k n` has `k` terminals and `n` internal vertices. The specification file spells out the matching semantics, explicit binary input, machine time and peak stack space, and the simultaneous success event for the randomized algorithm.

## Build and verify

Install Git, [Elan](https://github.com/leanprover/elan), and Python 3.8 or later. To build the formalization and run the specification checks and axiom audit with the pinned toolchain:

```sh
python3 Verification/verify.py --fresh --mathlib-cache
```

Use `python` on Windows.

## License

The Lean code is licensed under the [Apache License 2.0](LICENSE). Copyright in the paper remains with the author.

## Acknowledgment

ChatGPT assisted with the design of the Lean code.
