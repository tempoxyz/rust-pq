# Plan: a tight multi-user SUF-CMA bound

## Goal

For `n` users, bound the multi-user SUF-CMA advantage by the single-user bound's terms, each as one
`n`-instance advantage, instead of `n ×` the single-user bound (`MultiUser.lean`, which guesses
the forged user). The PRF hops are done: `mu_prf_hops` (`MultiUserPrf*.lean`) gives

```
Adv_MU(A) ≤ Pr[g2MU n A] + Adv^{n-PRF}(bMU) + Adv^{n-PRF_msg}(bMsgMU)
```

This plan covers `Pr[g2MU n A]`.

## Shape of the result

```
Pr[g2MU n A] ≤ Adv^ITSR(bItsrMU) + seedColl n
             + Adv^{n-OpenPRE}(bOpenPreMU) + Adv^{n-TCR}(bTcrMU)
             + (w-2)·Adv^{n-UD}(rUdMU) + Adv^{n-PRE}(rPreMU) + Adv^{n-TCR_F}(rTcrMU)
```

- **ITSR stays single-instance.** Its inputs are `(PK.seed, PK.root, M)` and every user's
  signatures are targets of one game. The forgery is a fresh target unless two users share a
  public key. That costs `seedColl n`, the probability that two of `n` draws of `pkSeedDist`
  are equal: `≤ n² / 2 · max_s Pr[pkSeedDist = s]`.
- **Hash terms become `n`-instance problems.** The challenger draws `n` independent public seeds,
  targets are tagged with a user index, and a win on any instance counts. This is the same
  move as `listPrf` for the PRF terms. Each problem gets a sanity lemma
  `Adv^{n-X}(B) ≤ Σ_{i<n} Adv^{X'}(R_i B)` (guess the instance and simulate the others), where `X'` is
  the single problem with the cap raised to `n · numTargets`, so the `n`-instance assumption is
  implied by the single one (piece 2b). The cap must be raised: an `n`-instance adversary may aim
  all `n · numTargets` targets at one instance. The tight value is that in the ROM/QROM analyses an `n`-instance problem with
  distinct seeds behaves like one instance with `n·T` targets.

## Reuse

The single-user SUF proof (`Suf.lean`) covers every win by four pointwise events of
`(PK.seed, table, forgery, transcript)`: `evItsr`, `evOpen`, `evColl`, `evWots`
(`freshWin_cases`, the same-randomizer case through `evColl_of_coll`). In `g2MU` each event is
evaluated at the forged user's seed, table and own sub-transcript. So the case analysis is
reused unchanged, and each branch only needs a new adversary that serves all `n` users.

## Pieces (one draft PR each, stacked)

| # | branch | content | depends on |
|---|---|---|---|
| 1 | `mu-tight/1-split` | `g2MUW` (game `G2` for `n` users with a win predicate over seeds, tables and output); the per-user transcript projection; `g2MU_le_events`: `Pr[g2MU] ≤ Σ` of the four per-user events. No assumption. Also this plan. | PR #11 |
| 2 | `mu-tight/2-problems` | `n`-instance SM-DT-TCR, OpenPRE, UD, PRE as lifts of the VCVio problems through `thN` (so the VCVio games apply unchanged); `seedColl` and `seedColl_le` | 1 |
| 2b | `mu-tight/2b-hybrid` | sanity lemmas `Adv^{n-X}(B) ≤ Σ_{i<n} Adv^{X'}(R_i B)`, `X'` the single problem with cap `n · numTargets` (guess the instance, simulate the others; a hybrid over instances for UD). Not needed by the bound; it shows the `n`-instance assumption follows from the single one | 2 |
| 3 | `mu-tight/3-itsr` | `bItsrMU`; ITSR branch `≤ Adv^ITSR + seedColl` | 1, 2 |
| 4 | `mu-tight/4-coll` | `bTcrMU`; collision branch `≤ Adv^{n-TCR}`, pointwise from `findCollision_sound` | 2 |
| 5 | `mu-tight/5-open` | `bOpenPreMU`; FORS open-preimage branch, the hidden-leaf embedding per user | 2 |
| 6 | `mu-tight/6-wots` | `n`-instance WOTS game, embedding (`bWotsMU`), the UD hybrid and the final PRE/TCR step | 2 |
| 7 | `mu-tight/7-headline` | composition with `mu_prf_hops`, resource counts, the per-set instances, `REDUCTION_STATUS.md` | 3–6 |

Risk, in order: 6 (the WOTS embedding and hybrid are the largest single-user files), then 5.
Pieces 3 and 4 are small. If 6 stalls, piece 7 can still state the bound with the WOTS branch as
`Pr[g2MUW evWotsMU]`, marked open.

## Status

- [x] PRF hops (`MultiUserPrfHop.lean`, `MultiUserPrfMsgHop.lean`)
- [x] 1 split (`MultiUserSplit.lean`)
- [x] 2 problems (`MultiUserProblems.lean`)
- [~] 2b hybrid sanity lemmas (`MultiUserHybrid.lean`): done for SM-TCR (`tcrN_le_sum`), SM-PRE
  (`preN_le_sum`) and SM-UD (`udN_le_sum`, a hybrid over instances). Open for SM-DT-OpenPRE
  (`openPreN`): its game is a different shape (committed target list truncated to the cap, inputs
  sampled by the challenger, sticky validity monitor, opening oracle after the seed reveal), so
  `R_i` must commit the instance-`i` tweaks of the kept prefix, sample the other instances' inputs
  itself in `find`, interleave the images, and simulate openings. The proof needs a riffle lemma
  (iid draws in order = the instance-`i` draws and the others, merged), a lens with an invariant for
  `pick` (the monitor's validity bit is not a function of the projection in general), validity of the
  `n`-instance monitor implying validity of the projected one, and injectivity of the local index on
  instance-`i` positions (for `j ∉ opened`). Not attempted here.
- [ ] 3 ITSR
- [ ] 4 collision
- [ ] 5 open preimage
- [ ] 6 WOTS
- [ ] 7 headline
