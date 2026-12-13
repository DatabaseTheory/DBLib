/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.RelCalc.ToRelAlg

/-!
Checked queries preserve fixed-domain semantics.
Ordinary clients use the public translation certificate.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open RelAlg RelCalc

/- Public statements use only ordinary interfaces. -/
run_meta do
  let info ← Lean.getConstInfo `RelCalc.Query.toRelAlg_correct
  for name in info.type.getUsedConstants do
    if Lean.isPrivateName name then
      throwError "private name in the public statement: {name}"
  let env ← Lean.getEnv
  for name in [`RelCalc.ToRelAlg.contextTuple,
      `RelCalc.ToRelAlg.mem_compileFormula_adom,
      `RelCalc.ToRelAlg.compileFormula_correct] do
    if (env.find? name).isSome then
      throwError "proof helper exposed as an ordinary API: {name}"

------------------------------------------------------------
-- Public Semantic Clients
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}
variable (q : Query Γ δ)
variable (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
variable (I : Instance Γ δ) (σ : Assignment δ)

/- Observe the public translation at the source heading. -/
private def sourceView : RAExpr Γ δ :=
  ⟨q.raw.toRelAlg Γ fresh, q.heading,
    q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩

/- The public certificate identifies all source tuples. -/
private theorem sourceView_eval :
    (sourceView q fresh hFresh).eval I = q.answer I := by
  have hView : q.toRelAlg fresh hFresh = sourceView q fresh hFresh :=
    RAExpr.ext rfl
  have hEqual := QueryDenotation.eval_eq
    (q.toRelAlg_correct fresh hFresh) I
  rw [hView] at hEqual
  exact eq_of_heq (Sigma.mk.inj hEqual).2

/- An unused existential still needs a domain witness. -/
example (x : SortedVar ι) (hBody : q.raw.body = .exists x .top)
    (hOutput : q.raw.output = []) (t : SortedTuple q.heading δ) :
    t ∈ (sourceView q fresh hFresh).eval I ↔
      (q.adom I x.sort).Nonempty := by
  refine (Iff.of_eq (congrArg
    (fun R : SortedRelation q.heading δ => t ∈ R)
    (sourceView_eval q fresh hFresh I))).trans ?_
  refine (q.mem_answer I t).trans ?_
  refine (q.adomSat_iff_outputMatches I t).trans ?_
  constructor
  · rintro ⟨σ', hSat, _⟩
    rw [hBody, RawFormula.satIn_iff, RawFormula.sat_exists] at hSat
    obtain ⟨d, hd, _⟩ := hSat.2
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨σ, ?_, ?_⟩
    · rw [hBody, RawFormula.satIn_iff, RawFormula.sat_exists]
      refine ⟨?_, d, hd, (RawFormula.sat_top _ _ _).mpr trivial⟩
      intro y hy
      simp only [RawFormula.freeVars, Finset.erase_empty,
        Finset.notMem_empty] at hy
    · rw [VariableContext.outputMatches_iff, hOutput]
      exact fun _ _ h => False.elim (List.not_mem_nil h)

/- Universal falsehood holds precisely on empty domains. -/
example (x : SortedVar ι) (hBody : q.raw.body = .forall x .bot)
    (hOutput : q.raw.output = []) (t : SortedTuple q.heading δ) :
    t ∈ (sourceView q fresh hFresh).eval I ↔
      ∀ d, d ∉ q.adom I x.sort := by
  refine (Iff.of_eq (congrArg
    (fun R : SortedRelation q.heading δ => t ∈ R)
    (sourceView_eval q fresh hFresh I))).trans ?_
  refine (q.mem_answer I t).trans ?_
  refine (q.adomSat_iff_outputMatches I t).trans ?_
  constructor
  · rintro ⟨σ', hSat, _⟩ d hd
    rw [hBody, RawFormula.satIn_iff, RawFormula.sat_forall] at hSat
    exact (RawFormula.sat_bot _ _ _).mp (hSat.2 d hd)
  · intro hEmpty
    refine ⟨σ, ?_, ?_⟩
    · rw [hBody, RawFormula.satIn_iff, RawFormula.sat_forall]
      refine ⟨?_, fun d hd => False.elim (hEmpty d hd)⟩
      intro y hy
      simp only [RawFormula.freeVars, Finset.erase_empty,
        Finset.notMem_empty] at hy
    · rw [VariableContext.outputMatches_iff, hOutput]
      exact fun _ _ h => False.elim (List.not_mem_nil h)

end
