# Primorial gaps and perturbation obstructions for Erdős #854(ii)

**Erdős #854(ii) remains open.** This release proves limits on the gap lengths
obtainable by changing a single covering configuration. It also certifies every
positive even length through **762,996** at the 10,070th primorial. Neither result
controls the full set of lengths relative to the maximum at every large index.

Version 0.1.0 · Nicolas Fernando Martini <nmartini.dev@gmail.com> · Apache-2.0

## The question

Let $P_k$ be the product of the first $k$ primes. Sort the integers in
$[1,P_k)$ coprime to $P_k$. Write $D_k$ for the **set** of differences between
successive entries, omitting the wraparound pair, and $M_k=\max D_k$ for $k\ge2$.
For example, the list at $k=2$ is $1,5$, so $D_2=\{4\}$.

[Part (ii)](https://www.erdosproblems.com/854) asks whether some absolute
$c>0$ satisfies $|D_k|\ge cM_k$ for every sufficiently large $k$.
Part (i) asks for an estimate of the first missing positive even length.

[Obstruction.lean](Obstruction.lean) uses the five definitions from
[problem 235](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/235.lean)
and [problem 854](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/854.lean)
verbatim. [Audit.lean](Audit.lean) records the exact proposition as `PartII`
and supplies no proof of it. The [statement audit](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/main/audits/FormalConjectures/ErdosProblems/854/Erdos854-erdos_854-parts-ii.json)
also explains the eventual quantifier.

## Lean results

The following names are in the `Obstruction` namespace. The full list of 26
audited declarations appears in [Audit.lean](Audit.lean).

* **Uniform lower tail.** For $t$ distinct primes with reciprocal sum $\mu$,
  let $A$ count integers in $(x,x+N]$ divisible by at most $B$ of them.
  For natural $B\le\mu$, `lower_tail` gives
  $$A(\mu-B)^2\le N\mu+t^2+2\mu t.$$
  The bound follows by summing a centered square. For fixed $B$ and the
  first $k$ primes, `few_at_maximum` gives $A=o(M_k)$ uniformly in $x$
  when $N=M_k$.
* **Changing residues.** For fixed $B$, `anchored_obstruction` bounds the
  number of possible right offsets from a fixed left offset by $o(M_k)$,
  even when the changed primes depend on the offset. If both endpoints
  move inside one covered window of length $M_k$, `one_edit_obstruction`
  gives the same conclusion for at most one changed prime.
* **Deleting subsets.** Label each site of $[0,M]$ by its set of covering
  primes. For a fixed pool $Q$, let $C$ count the distinct labels contained
  in $Q$. Delete any subset of $Q$ and take successive exposed sites.
  Across all subsets, `subset_drop_bound` gives at most
  $2C(\lfloor\sqrt M\rfloor+1)$ distinct lengths. For odd primes and
  lengths above two, `drop_pair_mem` realizes these lengths as internal
  gaps by the Chinese remainder theorem (CRT). Reassigning primes to
  repair interior sites can produce lengths outside this bound.
* **Maximality.** If $\ell\mid m$ and $m>1$, `reserve_bound` says that
  every window of $\max(2,\mathrm{maxGap}(m))$ consecutive integers contains
  more units modulo $\ell$ than there are prime factors of $m$ absent from
  $\ell$. Otherwise one could use a distinct new prime for each unit and
  produce a window without a unit modulo $m$.
* **Lag.** The inequality $M_k\le(m+1)M_{k-m}$ fails at $k=6,m=4$.
  The example in `Audit.lean` uses the gap from 9,439 to 9,461 and
  $M_2=4$ to prove the strict reverse inequality. The scan below gives
  $M_6=22$. Separately, `Ramp.no_uniform_fraction` concerns an abstract
  family of nested sets with slow growth and delayed coverage. Its examples
  need not occur at primorials.

## Exact finite checks

[scan.cpp](checks/scan.cpp) tests odd integers in blocks of 64 using periodic
coprimality masks. Reflection $x\mapsto P_k-x$ reduces the scan to the lower
half plus the central gap. It checks the totient count at every level.
[atlas.py](checks/atlas.py) compares the entire gap set and first maximum
witness with the table and tests the witness by direct gcd calculations.

| $k$ | $M_k$ | Distinct lengths | Missing evens through $M_k$ | First left endpoint for $M_k$ |
|---:|---:|---:|:---:|---:|
| 2 | 4 | 1 | 2 | 1 |
| 3 | 6 | 3 | none | 1 |
| 4 | 10 | 5 | none | 1 |
| 5 | 14 | 7 | none | 113 |
| 6 | 22 | 10 | 20 | 9,439 |
| 7 | 26 | 13 | none | 217,127 |
| 8 | 34 | 16 | 32 | 60,043 |
| 9 | 40 | 20 | none | 20,332,471 |
| 10 | 46 | 23 | none | 417,086,647 |
| 11 | 58 | 29 | none | 74,959,204,291 |

### Certificate at level 10,070

[frontier.py](checks/frontier.py) reads [frontier.json](checks/frontier.json).
Entries are indexed by increasing primes through 105,533. A residue $r_p$
covers sites $y\equiv r_p\bmod p$. CRT gives a shift $z\equiv-r_p\bmod p$
for every prime simultaneously. A pair of uncovered endpoints with covered
interior thus gives consecutive units. For length above two the pair cannot
straddle a multiple of $P_k$, since the immediate neighbors of any multiple
are units. Reducing the left endpoint modulo $P_k$ therefore gives an internal
gap. The code checks length two directly at $P_k/2-4$.

* The `base` vector reserves 38 primes (entries $-1$) and leaves 31 holes
  in $[0,762696]$. Assign each covered site to its first covering prime.
  Write $L_p$ for its assigned count. For a site $x$ missed by all primes
  through 1,000, its cost is the sum of $\max(0,L_p-1)$ over primes
  covering $x$. Keep sites with $31+2\,\mathrm{cost}(x)\le38$.
* For two kept endpoints release the set $J$ of primes covering either.
  Every new hole had an owner in $J$. Counting the two uncovered endpoints
  separately leaves at most
  $31+\sum_{p\in J}L_p-2\le38+|J|-2$ interior holes.
  Each hole rules out at most two available primes, since each distance
  to an endpoint is positive and below $1000^2$, and the available primes
  exceed 1,000. Assign a distinct allowed prime greedily to each hole,
  then choose unused residues to miss both endpoints.
* An integer bitset collects differences from the first 1,500 kept sites
  to all 19,346 kept sites. For the other 184 lengths the verifier applies
  each `[length, start, edits]` row to `high` and checks both endpoints
  and every interior position directly. Edits use zero-based prime indices.

The final mask covers all 381,498 positive even lengths through 762,996.
This is a lower bound. The actual maximum and first missing even length at
this level are unknown here. The finite computations use C++ and Python,
outside the Lean kernel.

## Prior work and scope

As checked on 30 December 2026, [Erdős Ledger](https://erdosledger.com/problems/854),
[Erdős Problems](https://erdosproblems.ai/problems/854) and
[Erdős Problem a Day](https://erdosproblemaday.com/problem/854) list the
problem as open. We make no priority claim for the numerical bounds.

* [Ziller](https://arxiv.org/abs/2007.01808) treats gaps in the periodic
  convention. [White](https://erdosproblemaday.com/report/854) reports an
  initial interval on the $k\log\log k$ scale. The December submissions by
  [jartox11](https://erdosproblemaday.com/submission/w6s9uh),
  [Balsa](https://erdosproblemaday.com/submission/nbvxdh) and
  [Ameztoy](https://erdosproblemaday.com/submission/tpyjuf) give explicit
  bounds or finite witnesses. See also the
  [protected endpoint construction at level 10,070](https://github.com/tharunekam/math-work/blob/c407f2639507703fcdc536824d78943f799bb8f1/research/math-fleet/workers/w388/research/constructive-primorial-covers/protected-menu/PROTECTED-MENU.md).
* [Yi Yu, 3 December 2026](https://zenodo.org/records/24767192) reports that
  for $\beta_2/(1+\beta_2)<\alpha<1$, with $\beta_2$ the dimension-two lower
  sieving limit, all positive even lengths through $M_k+c_\alpha r\log r$
  occur at every level $\ell\ge k+r$ for sufficiently large $k$ and integers
  $r\ge M_k^\alpha$. This compares different levels.
* [Cinna Davis and OpenAI Codex, 11–12 December 2026](https://github.com/1337isnot1337/solved-conjectures/tree/e2ec4f9506c3b72330a081a26838acd5f7d0c45e/results/erdos-854-primorial-gaps)
  report an initial interval through $c p_k\log p_k/\log_3 p_k$ (iterated
  logarithm), a transfer of all but $o(N)$ even lengths through a covered
  length $N$ with $O_\rho(\sqrt N/(\log N)^{3/4-\rho})$ extra primes for
  $0<\rho<1/4$, and convergence of $2|D_k|/M_k$ to one in natural density.
  Exceptional indices remain possible. These external arguments are outside
  the proofs checked here.

## Reproduce

On Linux with Git, Bash, GNU coreutils, Python 3.10+, a C++20 compiler and
[Elan](https://github.com/leanprover/elan), run the following from the root.

```sh
./verify.sh
```

The first run needs network access to obtain Lean 4.34.1, the pinned Lake
dependencies and Mathlib cache. The script checks the release hashes, builds
the proof, replays `Obstruction` with `leanchecker`, verifies the dependency
revisions, and compares all 26 axiom reports with
`[propext, Classical.choice, Quot.sound]`. It then runs both finite checks.

The default text check uses pinned SHA-256 hashes of the five declarations
and the type of `Erdos854.erdos_854.parts.ii`. Run
`python3 checks/formal.py --upstream` to compare against the two source files
at the linked commit over HTTPS. This checks text fidelity, without importing
an upstream proof.

See [CITATION.cff](CITATION.cff), [LICENSE](LICENSE) and [NOTICE](NOTICE).
