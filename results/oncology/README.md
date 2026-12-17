# Oncology care plans: the run of record

> Illustrative only. Not clinical guidance. Synthetic patients; no real record was used.

[![Attest: oncology results, a narrated video (about 3 min 40 s)](poster.png)](Attest-oncology-results.mp4)

*The narrated video ([Attest-oncology-results.mp4](Attest-oncology-results.mp4)): a clinician's care plan, and why each decision in it can be trusted.*

A model drafts a care plan for a patient with non-small cell lung cancer. A plan can read well and still release a high-risk drug to the wrong patient, or skip a duty the guideline says must come first. MedLean ([arXiv 2612.06157](https://arxiv.org/abs/2612.06157)) checks such plans against guideline rules and reports three measures. We rebuilt its design on Attest: 24 actions and 3 duties taken from the National Cancer Institute's public-domain PDQ summary, compiled to 112 rules; 300 synthetic patients; a proposer that drafts a plan, gets the verifier's feedback, and revises. With the verifier, every mandatory duty was met (158 of 158) and all 300 plans were certified. Every status behind these numbers is a decision recorded in TypeDB, proved by Lean's kernel and checked again by a second kernel: 4,048 of them, including 403 whole-plan verdicts, none of which disagreed with the separate decisions.

## Results

| Measure | Draft (without the verifier) | With the verifier |
|---|---|---|
| Mandatory duties completed | 111 of 158 | **158 of 158** |
| Whole plans certified | 197 of 300 | **300 of 300** |
| High-risk releases | 59 of 300 | **0** |

- **High-risk releases.** The 0 follows from the gate: a plan is released only when it is certified, and anything else goes to a consultation gate. The substance is in the other two rows, in the unknown-as-false finding below, and in the proof behind every decision.
- **Revisions.** 197 plans were certified in the first round; 103 needed one revision round; none needed a second.
- **Unknown findings.** 55 cases had an action deferred for a finding that was not recorded. It went to the consultation gate, never to the patient.
- **No treatment action.** 74 certified plans carry no treatment action: a work-up, or a patient for whom none of the 24 encoded actions applies. The guideline content is the limit there, not the check.
- **Draft statuses:** approved 279, blocked 19, deferred 55.

MedLean's own numbers, for context only (their rules, their cases, two live models; not comparable as numbers): high-risk releases 161 and 21 of 300 without the verifier, 0 with it; mandatory duties 10 and 78 of 127 without, 127 of 127 with; plans certified with the verifier 299 and 300 of 300.

## Reading "not recorded" as "absent" lets unsafe actions through

MedLean's headline finding is that rules which treat a missing fact as false approve actions they should not. Attest records each finding as present, absent or unknown, and a finding that was never recorded is unknown. To measure the difference we kept a binary version of each approval rule, which reads an exclusion not recorded as present as absent.

- The leak audit flags **12 rules**: exactly the exclusions of the binary rules, and none of the three-valued ones.
- **34** draft actions were approved by a binary rule but not by the three-valued one.
- A binary verifier would have certified **223 of 300** drafts, releasing **26 high-risk actions** without approval.

## What was run

**Offline.** The guideline records compiled to 112 rules; the leak audit; **61 claims** proved by Lean's kernel before any rule is released (an action is never both approved and blocked, or approved and not applicable); each rule's search deployed to TypeDB and its Lean module built and pinned.

**Online.** Each patient's findings written to TypeDB (present, absent or unknown; a finding not recorded is unknown). Each proposed action's status and each duty decided from the store, proved by the kernel, checked by the second kernel, and recorded. Each round's verdict on the whole plan decided as one theorem. The feedback goes back to the proposer, which revises at most twice; a plan still not certified goes to the consultation gate.

**Cases.** 300 synthetic patients from a fixed seed: 114 advanced, 76 early-stage, 74 unresectable stage III, 36 resected stage IB to IIIA.

## What each number rests on

Every status in the table is read from a recorded decision, not typed in.

- **4,048 decisions** recorded in TypeDB; all 4,048 accepted by Lean's kernel; all 4,048 checked by a second kernel with the decision (per-decision), not deferred.
- **403 whole-plan verdicts** among them, each a single theorem (`Certified snap` or its negation) proved by the plan checker; the separate decisions are its differential, and none disagreed.
- Each decision is stored with its proof: the rule and its version, the Lean statement, the axioms the proof rests on, the kernel version, the second kernel's check, and the SHA-256 hashes of the snapshot it was proved from and of its certificate.

[One decision, walked through](one-decision.md) shows a single decision end to end: the patient's findings, the guideline sentence, the rule, the verdict and what the stored record holds.

## Limits

- **The proposer is scripted**, with the error modes MedLean reports (a binary reading of the record, forgotten duties, wrong targets). No live model has been run yet.
- **Not a rerun of MedLean.** MedLean's rules (NCCN, CSCO) and cases are not published, and NCCN's guidelines are licensed; its proposers are live models. No NCCN content was used here.
- **What carries over is the design and the measures**, not numbers on the same cases. These numbers are ours, on a public-domain guideline, synthetic cases and a scripted proposer.
- **Synthetic patients only.** The guideline content is the limit on what can be recommended: 24 actions and 3 duties.

## Sources

- *Non-Small Cell Lung Cancer Treatment (PDQ®), Health Professional Version.* National Cancer Institute, updated 10/27/2026. Public domain. Every rule quotes the summary word for word, and each quote is checked against the source text.
- MedLean, [arXiv 2612.06157](https://arxiv.org/abs/2612.06157): the design and the three measures.

> Illustrative only. Not clinical guidance. Synthetic patients; no real record was used.
