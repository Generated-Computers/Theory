# Computer checks for "Strongly-Few Reachability, Mangroves and Logspace"

Plain Python 3, standard library only. The scripts of the five constituent preprints are kept in
five subfolders, so that no file had to be renamed (two preprints each had a `walks.py`, two a
`common.py`) and no import or path had to be changed. Run every script from its own subfolder:

```
cd verification/<subfolder>
python3 <script>.py
```

The scripts print theorem numbers of the original preprints. The tables below give the numbers
of the consolidated paper (`../paper.pdf`). Each subfolder also contains `README-original.md`, the
README of the constituent preprint, with its full commands and outputs in the old numbering; the
`out_*.txt` files in `factorization/` are the recorded outputs of that preprint.

All scripts that finish within a few minutes were rerun on 24 November 2026 for this
consolidation; every rerun reported 0 failures or "all checks passed". Two long runs were not
rerun (marked below); their recorded outputs are in `factorization/out_obstructions.txt` and
`factorization/out_density8.txt`. The proofs do not depend on any of these checks.

## `reachul/` (from "Strongly-Few Reachability Is in ReachUL")

| script | what it checks (consolidated numbering) | time | rerun result |
|---|---|---|---|
| `check_capped.py [seed]` | Listings 1-2 and Theorem 3.8 on all 4,213,000 instances with n <= 4, k <= 3, on random simple digraphs (5 <= n <= 7) and, in the form of Proposition 3.9, on random multigraphs; Lemmas 3.3, 3.5, 3.6 and Remark 3.7 | 7 s | 0 mismatches |
| `check_budgets.py [seed]` | Theorem 2.25 and Corollary 2.27 on about 2.1·10^7 (graph, root, budget) triples; Remark 2.28 for B <= 12; Listing 3 / Theorem 4.1; Lemma 4.3; the reductions of Theorem 4.4 and Corollary 4.6 | 39 s | 0 mismatches |
| `check_lift.py [seed]` | the controller of Definition 5.7 with its prime and all alpha scanned; Lemma 5.3 (separating points), Lemma 5.6 (certified fibres exact), Remark 5.9 (diamond, primes 7 and 5); STCON_sf through U(G) and the lift (Corollary 5.11) | 9 s | 0 mismatches |
| `walks.py` | helper module (reference walk counts) | - | - |

## `thresholds/` (from "Strongly-Few Reachability with Binary Thresholds Is PL-Complete")

| script | what it checks | time | rerun result |
|---|---|---|---|
| `rooted_completeness.py [nmax]` | Theorem 2.25 on 1,090,342 budget vectors; Lemma 7.2 (layering, with n+1 and 2n layers; n layers fail on 409 instances as a control); Lemma 7.1 for k = 2, 3; the two-cone reduction of Theorem 7.6; the reduction of Lemma 7.4 on 3000 random reach-unambiguous graphs | 137 s | 0 failures |
| `binary_threshold.py` | the hardness reduction of Theorem 9.1 on toy PL machines (every R in [0, 2^T], T <= 5); the comparison machine with exactly K+1 accepting branches; the GapL conjunction of the membership proof; the length bound and reductions of Theorem 9.4 | 2 s | 0 failures |
| `fingerprints.py [trials]` | Theorem 11.1 (a)-(c) on 10,654 endpoints with real primes; Lemma 11.2 against enumerated walks; the root-budget decision of Theorem 11.3; controls: floor decoding wrong on 181 endpoints, one evaluation point wrong on 518 | 8 s | 0 failures |
| `zero_test.py` | Propositions 10.1, 10.2, 10.3 | 1 s | 0 failures |
| `strongfew_hardness.py` | the construction of Theorem 8.1 with subdivided parallel transitions | < 1 s | 0 failures |
| `svd_check.py` | Proposition 7.10 with an exact SVD (one-sided Jacobi, pure Python) of I − A for the barrier graphs with 73 and 139 vertices: L⁻¹(s,t) = 1 recovered; truncated SVD, a random threshold in [ζ,2ζ), Tikhonov and the polynomial filter all give 0.0256 (r = 40) and 0.0101 (r = 100), below the bound of Claims 1 and 2 in the proof (0.15 to 0.83) | 4 s | output in `out_svd_check.txt` |
| `lay_svd.c` | Proposition 7.10(b): exact SVD (one-sided Jacobi, C) of I − A for the layered graph of Apers–Edenhofer built from the barrier graph, 380 / 930 / 1,260 vertices; L⁻¹((s,0),(t,n)) = 1 recovered, the four filters give 0.07–0.16 on the two larger graphs, κ as in the proof. Also the reversed instance (part (c)): 0.09–0.11 | 4 min | output in `out_lay_svd.txt` |
| `lay_back.c` | Proposition 7.10(c) (backward promise after the layering): on exact SVDs with 380 and 930 vertices, checks the form of the row x of walk counts, the disjoint supports of the rows y^μ, that the low, band and high groups add up to the estimate, and every inequality of the proof (Claims 1 and 3 and the three group bounds), for all four filters; the layer partition uses a parameter τ in place of the asymptotic thresholds. Prints "all inequalities hold" | 1 min | output in `out_lay_back.txt` |
| `robust_barrier.py` | Proposition 7.11 (the estimate carries no information): for the graphs G1 and G0 with 41 to 77 vertices, the identity ‖y‖² − y_t⟨x,y⟩ = −1 in exact integers, ‖R‖_F² ≤ n + r + 3 in exact dyadic arithmetic, the spectral gap σ_{n−1} ≥ 1/‖R‖_F (measured 0.44 to 0.47), η ≤ ‖R‖_F θ, and for three thresholds and four filters that the entry on G1 is below the bound of the proof and the entry on G0 is 0 (44 cases). Truncated estimate on G1: −3.3·10⁻⁶ (m = 8) and −9.0·10⁻⁹ (m = 12), against 0.135 and 0.089 on the graph of Proposition 7.10(a). Prints "all inequalities hold" | 3 s | output in `out_robust_barrier.txt` |
| `lay_robust.c` | The graphs of Proposition 7.11 after the layering, with 462 and 812 vertices: for thresholds 0.1 to 0.003 the truncated estimate on lay(G1) is 0.023 to 0.080 and changes with ζ, while lay(G0) gives 0; under the forward promise the cancellation does not survive the layering (Problem 36.4) | 30 s | output in `out_lay_robust.txt` |
| `lay_back_robust.c` | Proposition 7.12 (the layering under the backward promise): exact Jacobi SVDs of I − A for lay(H1) and lay(H0) with m = r = 4, 6, 8 (462, 992, 1,722 vertices). Checks the walk-count promise, ‖x‖² = 4n − 3, the identity β⟨x,Y⟩ − ‖Y‖² = 1, ⟨x,w⟩ = −θ², ‖w‖² ≤ 2/(r+2), the value of ‖Nw‖² and ‖Nw‖² ≤ 4/r + 2θ⁴, the identity ⟨u_j,w⟩ = σ_j⟨v_j,Nw⟩ for every j, and for four thresholds and four filters every inequality of the proof (48 cases); lay(H0) gives 0. Prints "all identities and inequalities hold" | 4 min | output in `out_lay_back_robust.txt` |
| `lay_lapack.c` | Larger layered graphs with the LAPACK SVD (compile with `-llapack`, on macOS `-framework Accelerate`): lay(H1) with m = r = 10 (2,652 vertices), truncated estimate −4.4·10⁻³ to 8·10⁻⁵ for ζ from 0.03 to 0.001; lay(G1) forward, 0.018 to 0.032, changing with ζ; forward with s reaching the gadget by a path of length 2m+1, m = 12, r = 4, 6, 8 (4,830 to 6,006 vertices): −0.031, −0.015, −0.0083 at every threshold from 3·10⁻⁴ to 3·10⁻³; the no-instances give 0 | 5 min | output in `out_lay_lapack.txt` |
| `pinv_barrier.py` | the bound in the proof of Proposition 7.10 for the truncated inverse, evaluated from exact walk counts for the threshold 1/(10n^4): L⁺_ζ(s,t) <= 0.032 for m = 60, r = 2000, and <= 0.020 for r = 5000, while N(s,t) = 1. It evaluates the bound of Claims 1 and 2 in the proof; it does not compute a singular value decomposition | < 1 s | output in `out_pinv_barrier.txt` |
| `walks.py` | helper module | - | - |

## `logspace/` (from "Total Strongly-Few Reachability Is in Logspace for Logarithmic Block-Cyclomatic Width")

| script | what it checks | time | rerun result |
|---|---|---|---|
| `choice_compressed.py [seed]` | Theorem 12.1 on all 29,853 DAGs with <= 5 vertices; the decider of Theorem 12.4 with replayed choice strings in 36,198 runs; the bound of Lemma 12.3 (attained) | 14 s | 0 errors |
| `bypass_pruning.py [seed]` | the decider of Theorem 13.6; Lemmas 13.2-13.4 and Corollary 13.5, with GF(2) independence of the bypass cycles checked at 105,133 pushes, on cyclic inputs too | 5 s | 0 errors |
| `cycle_signatures.py [seed]` | Theorem 14.4 (signature counting and cycle detection); Lemma 15.1 against Tarjan's algorithm; Lemma 15.2 (route lemma and product formula); the decider of Theorem 15.3 in 301,045 runs | 81 s | 0 errors |
| `robustification.py [seed]` | all claims of Theorem 17.1 (including infinite counts and connectivity); Propositions 16.1, 16.2 and 17.4 | 1 s | 0 errors |
| `examples.py` | Table 2 (Remark 15.6) | < 1 s | table reproduced |
| `leafrec/test.py` | the algorithm of Theorem 12.8 (leaf-budget recursion), all caps, B = 2, 3, against brute-force walk counts: all digraphs with loops on <= 4 vertices (k <= 2), all upward mangroves on 5 and 6 vertices under random relabellings, 2,000 random digraphs on 5-7 vertices; 2,926,066 total-language runs and 699,170 promise runs | 32 s | 0 mismatches (output in `leafrec/test_results.txt`) |
| `leafrec/bench.py`, `leafrec/bench_smallB.py` | peak stored bits and number of levels on random mangroves with up to 200 vertices | minutes | levels as predicted (`leafrec/bench*_results.txt`) |
| `leafrec/test_rooted.py` | Theorem 12.11: the RootFew_k decider and the promise algorithm with doubling caps, k <= 2 on all digraphs with loops on <= 4 vertices and all s, t, and k <= 3 on 3,000 random graphs on 5-9 vertices with an arbitrary (also cyclic) part outside the forward cone of s, 30% perturbed; 2,158,050 decider runs and 203,648 promise runs | 25 s | 0 mismatches (`leafrec/out_rooted.txt`) |
| `leafrec/leafrec.py`, `leafrec/test2.py` | the algorithm with a bit-accounted frame model; further random tests | - | - |
| `common.py` | helper module | - | - |

## `factorization/` (from "Strongly-Few Path Matrices Factor into Logarithmically Many Mangroves")

| script | what it checks | time | rerun result |
|---|---|---|---|
| `check_fixedpoint.py` | Theorem 18.1 by exhaustive search over all candidate matrices; Theorem 2.25 in the form of Remark 2.26 and Corollary 2.29 on 1,131,102 cases, cyclic graphs included | 25 s | all checks passed |
| `check_factorization.py` | Lemma 19.1, Theorem 19.2, Corollary 19.3, Theorem 20.1, Corollary 20.2, Theorem 20.3, Theorem 21.2 (factors multiplied back and verified to be mangrove factors), Remark 20.6, Theorems 22.1, 22.2, 26.3, 26.4; all 33,867 DAGs with <= 6 vertices and 300 random graphs | 26 s | all checks passed |
| `check_cyclomatic.py` | Lemma 23.2, Theorems 23.3, 23.5, 23.6, 23.8 (186 graphs with r = 2^c), 25.1, and c >= l(r) (Theorem 24.1) on 707,284 trimmed two-terminal DAGs | 36 s | all checks passed |
| `check_addition_chains.py` | Theorem 24.1: the construction for r <= 128 and the extraction from 3000 random graphs | 1 s | all checks passed |
| `check_density.py` | Table 3 for n <= 7, Theorem 26.1, Proposition 26.2 | 4 s | all checks passed |
| `check_density.py 8 6` | Table 3, row n = 8 (pruned search) | about 7 min | **not rerun**; recorded output `out_density8.txt` |
| `check_obstructions.py` | Theorem 25.4 and Remark 25.5 on 797,325 pairs (H, k); the extraction of Theorem 25.6; the families F_1, F_2, F_3 of Remark 25.7 | about 10 min | **not rerun**; recorded output `out_obstructions.txt` |
| `explore_min_factors.py` | Remark 21.6: least numbers of mangrove factors for T_4, T_5, D_2 | 4 s | 2, 3, 2 reproduced |
| `sfcommon.py` | helper module | - | - |

## `mangroves/` (from "Mangrove Reachability Is Logspace-Equivalent to Path Mass")

| script | what it checks | time | rerun result |
|---|---|---|---|
| `check_mass.py` | Theorem 18.3, Corollary 18.4, Proposition 18.5; Theorems 28.2, 28.3, 29.1; the verifier of Theorem 31.1 in 4,079,912 runs; Theorems 32.1-32.3 | 14 s | 0 failures |
| `check_mangrove.py` | Theorem 29.3, Lemma 29.4, every reduction of Lemmas 30.3-30.5 against promise-checking oracles (1,971,732 queries, no violation); Corollary 31.4 (a), (b) with adversarial promise algorithms; Lemma 31.3 | 171 s | 0 failures |
| `check_elimination_powers.py` | Theorem 33.1, Corollary 33.2, Propositions 33.3, 33.4, Theorem 33.6; Theorems 34.1, 34.3 (with tightness on n-cycles), Lemma 34.2, Theorems 34.5, 34.6, 34.8, Remark 34.10, Proposition 34.12; the chain argument of Theorem 35.2 | 25 s | 0 failures |
| `common.py` | helper module | - | - |
