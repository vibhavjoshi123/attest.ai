# One decision, walked through

> Illustrative only. Not clinical guidance. Synthetic patients; no real record was used.

This page follows a single decision from the guideline sentence to the stored proof: may synthetic patient **p0011** receive bevacizumab added to paclitaxel and carboplatin?

Every excerpt below is copied from a real file. The guideline records, compiled rules and Lean modules live in Attest's development repository under `examples/oncology/` and `examples/rules/oncology/`; they have not yet been ported to this repository, so each excerpt names the file it comes from. The stored record in step 5 comes from an earlier run on the same 300 patients (see the note there).

## 1. The guideline sentence

The rule quotes the NCI PDQ summary word for word. From *Non-Small Cell Lung Cancer Treatment (Health Professional Version)*, updated 10/27/2026, section "Factors Affecting Treatment Selection: History and molecular features":

> Patients with nonsquamous cell histology, good performance status, no history of hemoptysis or other bleeding, or recent history of cardiovascular events may benefit from the addition of bevacizumab to paclitaxel and carboplatin.

The guideline record that carries it (`examples/oncology/guideline.toml`):

```toml
[[action]]
id = "bevacizumab-carboplatin-paclitaxel"
says = "Bevacizumab added to paclitaxel and carboplatin for nonsquamous advanced disease with good performance status, no history of hemoptysis or other bleeding, and no recent cardiovascular event."
section = "Factors Affecting Treatment Selection: History and molecular features"
quote = "Patients with nonsquamous cell histology, good performance status, no history of hemoptysis or other bleeding, or recent history of cardiovascular events may benefit from the addition of bevacizumab to paclitaxel and carboplatin."
scope = ["advanced"]
requires = ["nonsquamous", "good-performance-status"]
excludes = ["hemoptysis-history", "bleeding-history", "recent-cardiovascular-event"]
risk = "high"
```

The quote is checked against the source text (`examples/oncology/sources/nsclc-treatment-hp.txt`), and the action is marked high-risk.

## 2. The rule, in plain words

**Approved** only when the scope (advanced disease) and every prerequisite (nonsquamous histology, good performance status) are recorded **present**, and every exclusion (hemoptysis history, bleeding history, a recent cardiovascular event) is recorded **absent**, with nothing in the record saying otherwise. A finding that is not recorded is unknown, and unknown never approves.

The compiled rule (`examples/rules/oncology/bevacizumab-carboplatin-paclitaxel/approved.rule`, generated from the record above; the long `names` line is left out here):

```
rule onc.bevacizumab-carboplatin-paclitaxel.approved v1
says "Bevacizumab added to paclitaxel and carboplatin for nonsquamous advanced disease with good performance status, no history of hemoptysis or other bleeding, and no recent cardiovascular event. Approved: the scope and every prerequisite recorded present, every exclusion recorded absent."

subject patient

collection findings : finding for subject via patient

conclude Approved when
  some finding sc in findings
  require sc.code = "advanced"
  require sc.state = "present"
  none of
    some finding scx in findings
    require scx.code = "advanced"
    require scx.state != "present"
  ...
  some finding x2 in findings
  require x2.code = "bleeding-history"
  require x2.state = "absent"
  none of
    some finding xx2 in findings
    require xx2.code = "bleeding-history"
    require xx2.state != "absent"
  ...
```

The same action has a binary twin, kept only to measure the unknown-as-false failure (`approved-binary.rule` in the same folder). Where the rule above asks for bleeding history recorded **absent**, the twin only asks that it is not recorded **present**:

```
  none of
    some finding x2 in findings
    require x2.code = "bleeding-history"
    require x2.state = "present"
```

On a patient whose bleeding history was never taken, the twin approves and the rule above does not. That difference, across all actions, is what the leak audit flags (12 rules, all of them binary twins).

Before release, Lean's kernel proved that the statuses of this action exclude each other, for example that it is never both approved and blocked by bleeding history (`statuses.family` in the same folder):

```
family onc.bevacizumab-carboplatin-paclitaxel.approved-vs-blocked-by-bleeding-history
  says "bevacizumab-carboplatin-paclitaxel is never both approved and blocked-by-bleeding-history"
  exclusive: approved, blocked-by-bleeding-history
```

The rule is also compiled to a Lean definition, which is the authority (`examples/oncology/lean/OncRules/Rules/Onc/BevacizumabCarboplatinPaclitaxel/Approved.lean`, opening lines):

```lean
def Approved (s : Snapshot) : Prop :=
  ∃ sc ∈ s.findings,
    sc.patient = s.subject ∧
    sc.retractedAt = none ∧
    sc.code = L34 ∧
    sc.state = .present ∧
    ¬ (∃ scx ∈ s.findings,
      scx.patient = s.subject ∧
      scx.retractedAt = none ∧
      scx.code = L34 ∧
      scx.state ≠ .present) ∧
    ...
```

(`L34` is the code `"advanced"`.)

## 3. The patient's findings

Patient p0011 is synthetic, drawn from the fixed seed (`examples/oncology/cases.py`, `cases(n=300, seed=2612)`), stage `advanced`. The findings this rule reads:

| Finding | Recorded |
|---|---|
| advanced | present |
| nonsquamous | present |
| good-performance-status | present |
| hemoptysis-history | absent |
| bleeding-history | absent |
| recent-cardiovascular-event | absent |

(p0011 has 23 findings in all, among them `nsclc`, `pathology-reviewed` and `genomic-results` present and every driver variant absent.)

## 4. The verdict

**Approved.** Every finding the rule needs is recorded with the state it needs, and nothing in the record contradicts one of them. The same draft was also decided against each of the action's other statuses (not applicable; blocked by each of the five findings), and each came back "not" — which is what the library claims above guarantee.

## 5. What the stored record holds

The fields below are those of a real recorded decision, exported from TypeDB: decision `dec-0c88614c344d4072`, from an **earlier run on the same 300 patients** (2026-12-14, the same seed and rule `v1`). The run of record (2026-12-17) ran the same 300 patients; its records are not reproduced here, and its decision ids and hashes are its own (a snapshot carries the ledger times at which the findings were written).

| Field | Value |
|---|---|
| rule | `onc.bevacizumab-carboplatin-paclitaxel.approved v1` |
| verdict | `Approved` |
| decided by | `witness` |
| as of | `2026-12-14T19:35:02` |
| Lean statement | `OncRules.Rules.Onc.BevacizumabCarboplatinPaclitaxel.Approved.Approved D.h263329009810.snap` |
| proof term | `attest-elab: positions ["p0011-advanced", "p0011-nonsquamous", "p0011-good-performance-status", "p0011-hemoptysis-history", "p0011-bleeding-history", "p0011-recent-cardiovascular-event"]` |
| axioms the proof rests on | `Classical.choice`, `Quot.sound`, `propext` |
| kernel | `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` |
| second kernel | `per-decision` (checked with the decision, not deferred) |
| snapshot SHA-256 | `26332900981019b8848f9a9bcb8bc607afd11c1d7dcf71fbf9980bd1d60943fd` |
| certificate SHA-256 | `1d03df9552280373a6423fb96d34e0c14873bea6a6e7a069fb07b9022fcdaff8` |

Two more properties are derived from these fields, never claimed, and `recheck` derives them again from storage:

- **Trust tier: `kernel`.** The proof rests on Lean's three standard axioms only (`runner.trust_tier`).
- **Proof method: `mixed`.** A witness for a rule with `none of` blocks: part of the proof follows the six named findings, and part is decided by scanning the snapshot (`rulec.proof_method`). A cost axis, not a trust axis: every method is kernel-checked.

What the fields mean:

- The **snapshot** is the patient's findings as of the decision time, each with its code, fact id, patient, recorded-at and retracted-at times, source and state. The kernel proves the statement about that snapshot, not about the live database, and the snapshot's hash is stored so the same proof can be checked again later from storage alone.
- The **proof term** names the six findings the approval rests on.
- The **certificate hash** identifies the accepted proof's certificate. With the decision, the store also keeps the exact rule and type artifacts it was checked against, so the decision can be re-verified later.

In the run of record, this is one of 4,048 decisions like it, each accepted by Lean's kernel and checked by a second kernel.

> Illustrative only. Not clinical guidance. Synthetic patients; no real record was used.
