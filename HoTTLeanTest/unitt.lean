import HoTTLean.Frontend.Commands
import HoTTLean.Model.Unstructured.Interpretation
import HoTTLean.Model.Unstructured.InternalTheory
import HoTTLean.Groupoids.UHom
import HoTTLean.Groupoids.Funext

noncomputable section

/-! ## Theory -/

declare_theory unitt

namespace UniTT

unitt axiom funext {α : Type} {β : α → Type} (f g : (a : α) → β a) :
  (∀ a, Identity (f a) (g a)) → Identity f g

unitt axiom Unit : Type
unitt axiom u : Unit
unitt axiom uniq_u (u' : Unit) : Identity u' u

unitt #print u -- Prints `axiom u : Unit`
#print u -- Prints `def u : CheckedAx (Axioms.empty.snoc Unit) := …`

unitt def uniq_fn {A : Type} (f g : A → Unit) : Identity f g := by
  apply funext; intro; exact (uniq_u _).trans₀ (uniq_u _).symm₀

/-! ## Interpretation -/

open SynthLean
open CategoryTheory MonoidalCategory Model UnstructuredUniverse GroupoidModel

def Groupoid.asTy (G : Type 0) [Groupoid.{0,0} G] : (𝟙_ Ctx.{4}) ⟶ uHomSeq[0].Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj (Grpd.of G))

def sUnit : (𝟙_ Ctx.{4}) ⟶ uHomSeq[0].Ty :=
  Groupoid.asTy (Discrete _root_.Unit)

def sUnit' : (𝟙_ Ctx.{4}) ⟶ uHomSeq[1].Tm :=
  uHomSeq.code (Nat.zero_lt_succ _) sUnit

@[simp]
theorem sUnit'_tp : sUnit' ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU _ :=
  uHomSeq.code_tp (Nat.zero_lt_succ _) sUnit

def I : Interpretation Lean.Name uHomSeq where
  ax := fun
    | ``Unit, 1, _ => some sUnit'
    | _, _, _ => none

theorem I_wf : I.Wf Unit.snocAxioms where
  ax := by
    intro _ _ Ec
    unfold CheckedAx.snocAxioms Axioms.snoc at Ec
    split_ifs at Ec <;> cases Ec
    use sUnit'
    subst_vars
    unfold Unit
    simp [I, Interpretation.ofType, UHomSeq.nilCObj]
    exact ⟨⟨rfl, trivial⟩, sUnit'_tp.symm⟩

instance : Fact (I.Wf Unit.snocAxioms) := ⟨I_wf⟩

example : I.interpTm Unit.wf_val = sUnit' := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val I Unit
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp sUnit']
  congr 1

/-! ## Full Groupoid Model Semantics of `UniTT` (`funext`, `Unit`, `u`, `uniq_u`, `uniq_fn`) -/

section FullGroupoidSemantics

open Lean Elab Term Qq SynthLean in
local elab "prove_funext_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(UniTT.funext.nfTp)
  let e2nf : Q(Expr Lean.Name) ← Meta.whnf q(GroupoidModel.funextExpr Lean.Name)
  let wf2 ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v1 UniTT.funext.tp) :=
    (q(UniTT.funext.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] UniTT.funext.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (T := UniTT.funext.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  return q(congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf ▸ $res)

/-- Unfolded normal form of `UniTT.uniq_u.tp`. -/
def uniqUExpr : SynthLean.Expr Lean.Name :=
  .pi 0 0 (.el Unit.val) (.Id (.el Unit.val) (.bvar 0) u.val)

open Lean Elab Term Qq SynthLean in
local elab "prove_uniq_u_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(UniTT.uniq_u.nfTp)
  let e2nf : Q(Expr Lean.Name) ← Meta.whnf q(UniTT.uniqUExpr)
  let wf2 ← (checkTp (E := q(UniTT.u.snocAxioms))
    q(UniTT.u.wf_snocAxioms (UniTT.Unit.wf_snocAxioms (Axioms.empty_wf Lean.Name)))
    q([]) q(0) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp UniTT.u.snocAxioms [] 0 $v1 UniTT.uniq_u.tp) :=
    (q(UniTT.uniq_u.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp UniTT.u.snocAxioms [] 0 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := UniTT.u.snocAxioms) (Γ := []) (l := 0)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(UniTT.u.snocAxioms ∣ [] ⊢[0] UniTT.uniq_u.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := UniTT.u.snocAxioms) (Γ := []) (l := 0)
      (T := UniTT.uniq_u.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  return q(congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf ▸ $res)

/-- Definitional equality between `UniTT.funext.tp` and `GroupoidModel.funextExpr`,
kernel-checked via `equateTp`. -/
theorem funext_tp_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1] funext.tp ≡ funextExpr Lean.Name :=
  prove_funext_tp_eq

/-- Definitional equality between `UniTT.uniq_u.tp` and `UniTT.uniqUExpr`,
kernel-checked via `equateTp`. -/
theorem uniq_u_tp_eq_nf :
    u.snocAxioms ∣ [] ⊢[0] uniq_u.tp ≡ uniqUExpr :=
  prove_uniq_u_tp_eq

/-- Semantic element `u : Unit` in `GroupoidModel.uHomSeq[0].Tm`. -/
def su : (𝟙_ Ctx.{4}) ⟶ uHomSeq[0].Tm :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj ⟨Grpd.of (Discrete _root_.Unit), Discrete.mk ()⟩)

@[simp]
theorem su_tp : su ≫ uHomSeq[0].tp = sUnit := by
  apply toCoreAsSmallEquiv.injective
  rfl

private theorem var_sUnit_eq_disp_su :
    uHomSeq[0].var sUnit = uHomSeq[0].disp sUnit ≫ su := by
  apply toCoreAsSmallEquiv.injective
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · rcases h1 : (toCoreAsSmallEquiv (uHomSeq[0].var sUnit)).obj x with ⟨b1, f1⟩
    rcases h2 : (toCoreAsSmallEquiv (uHomSeq[0].disp sUnit ≫ su)).obj x with ⟨b2, f2⟩
    have hb1 : b1 = Grpd.of (Discrete _root_.Unit) := by
      have : ((toCoreAsSmallEquiv (uHomSeq[0].var sUnit)).obj x).base =
          Grpd.of (Discrete _root_.Unit) := rfl
      simpa [h1] using this
    have hb2 : b2 = Grpd.of (Discrete _root_.Unit) := by
      have : ((toCoreAsSmallEquiv (uHomSeq[0].disp sUnit ≫ su)).obj x).base =
          Grpd.of (Discrete _root_.Unit) := rfl
      simpa [h2] using this
    subst hb1; subst hb2
    have hf : f1 = f2 := Subsingleton.elim (α := Discrete _root_.Unit) f1 f2
    subst hf
    exact h2.symm
  · apply CategoryTheory.Functor.Grothendieck.Hom.ext
    · apply eq_of_heq
      apply Discrete.Hom.hext <;> rfl
    · refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := Discrete _root_.Unit) _ _)
        (fun _ _ _ => eq_of_heq (by apply Discrete.Hom.hext <;> rfl))

/-- Semantic identity type `Id u' u` over `ext sUnit`. -/
abbrev sUniqUId : uHomSeq[0].ext sUnit ⟶ uHomSeq[0].Ty :=
  (uHomSeq.idIntro 0).Id (uHomSeq[0].var sUnit) (uHomSeq[0].disp sUnit ≫ su)
    (uHomSeq[0].var_tp sUnit) (by rw [Category.assoc, su_tp])

/-- Semantic witness for `UniTT.uniq_u : ∀ (u' : Unit), Identity u' u`. -/
def sUniqU : (𝟙_ Ctx.{4}) ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).lam sUniqUId
    ((uHomSeq.idIntro 0).refl (uHomSeq[0].var sUnit) (uHomSeq[0].var_tp sUnit))
    (by
      rw [(uHomSeq.idIntro 0).refl_tp]
      simp only [sUniqUId, var_sUnit_eq_disp_su])

theorem sUniqU_tp :
    sUniqU ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi sUniqUId :=
  (uHomSeq.polyPi 0 0).lam_tp _ _ _

/-- Full Groupoid interpretation witnessing all axioms of `UniTT` (`funext`, `Unit`, `u`, `uniq_u`). -/
def I_full : Interpretation Lean.Name uHomSeq where
  ax := fun
    | ``funext, 1, _ => some funextWitness
    | ``Unit, 1, _ => some sUnit'
    | ``u, 0, _ => some su
    | ``uniq_u, 0, _ => some sUniqU
    | _, _, _ => none

private def emptyInterp : Interpretation Lean.Name uHomSeq :=
  Interpretation.empty Lean.Name uHomSeq

private theorem emptyInterp_wf : emptyInterp.Wf (.empty _) where
  ax := by simp [Axioms.empty]

private instance : Fact (emptyInterp.Wf (.empty _)) := ⟨emptyInterp_wf⟩

private theorem sUnit'_mem_I_full :
    sUnit' ∈ I_full.ofTerm uHomSeq.nilCObj 1 Unit.val := by
  unfold CheckedAx.val Unit
  simp only [Interpretation.ofTerm, I_full, UHomSeq.nilCObj, Part.pure_eq_some]
  refine ⟨trivial, ?_⟩
  conv => rhs; rw [← Category.id_comp sUnit']
  congr 1

private theorem sUnit_mem_I_full :
    sUnit ∈ I_full.ofType uHomSeq.nilCObj 0 (.el Unit.val) :=
  I_full.mem_ofType_el.2
    ⟨by get_elem_tactic, sUnit', sUnit'_mem_I_full,
      sUnit'_tp, (uHomSeq.el_code (Nat.zero_lt_succ _) sUnit).symm⟩

private theorem funext_tp_mem_I_full :
    FunextCtx.T₀ ∈ I_full.ofType uHomSeq.nilCObj 1 funext.tp := by
  have h1 : emptyInterp.interpTy funext.wf_tp = emptyInterp.interpTy funext_tp_eq_nf.wf_right :=
    emptyInterp.interpTy_eq funext_tp_eq_nf
  have h2 : emptyInterp.interpTy funext_tp_eq_nf.wf_right = FunextCtx.T₀ :=
    Part.mem_unique (emptyInterp.interpTy_mem funext_tp_eq_nf.wf_right)
      (funextT₀_mem_ofType emptyInterp)
  have hmem : FunextCtx.T₀ ∈ emptyInterp.ofType uHomSeq.nilCObj 1 funext.tp :=
    (h1.trans h2) ▸ emptyInterp.interpTy_mem funext.wf_tp
  exact emptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h) hmem

abbrev checkedAxAxioms {E : Axioms Lean.Name} (_ : CheckedAx E) : Axioms Lean.Name := E

private theorem I_full_wf_u : I_full.Wf (checkedAxAxioms uniq_u) where
  ax := by
    intro c _ eq
    unfold checkedAxAxioms Axioms.snoc at eq
    split_ifs at eq with h1 h2
    · cases eq; subst h1
      exact ⟨su, rfl, sUnit, sUnit_mem_I_full, su_tp⟩
    · cases eq; subst h2
      refine ⟨sUnit', rfl, (uHomSeq.homSucc 0).wkU _, ?_, sUnit'_tp⟩
      unfold Unit
      simp only [Interpretation.ofType, UHomSeq.nilCObj, Part.pure_eq_some]
      exact ⟨⟨rfl, trivial⟩, rfl⟩
    · cases eq

private theorem uniqUExpr_mem_I_full :
    (uHomSeq.polyPi 0 0).Pi sUniqUId ∈
    I_full.ofType uHomSeq.nilCObj 0 uniqUExpr := by
  let Γ₁ : uHomSeq.CObj := uHomSeq.nilCObj.snoc (by get_elem_tactic) sUnit
  have hUnit1 : uHomSeq[0].disp sUnit ≫ sUnit ∈ I_full.ofType Γ₁ 0 (.el Unit.val) := by
    have hwk := I_full.mem_ofType_wk (X := sUnit) (by get_elem_tactic) sUnit_mem_I_full
    unfold CheckedAx.val Unit at hwk ⊢
    simp only [SynthLean.Expr.subst] at hwk
    exact hwk
  have hv0 : uHomSeq[0].var sUnit ∈ I_full.ofTerm Γ₁ 0 (.bvar 0) := by
    change uHomSeq[0].var sUnit ∈ (uHomSeq.nilCObj.2.snoc _ sUnit).var _ 0
    simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
    exact ⟨⟨rfl, trivial⟩, rfl⟩
  have hu1 : uHomSeq[0].disp sUnit ≫ su ∈ I_full.ofTerm Γ₁ 0 u.val := by
    unfold CheckedAx.val u
    simp only [Interpretation.ofTerm, I_full, Part.pure_eq_some]
    refine ⟨trivial, ?_⟩
    congr 1
  have hId : sUniqUId ∈ I_full.ofType Γ₁ 0 (.Id (.el Unit.val) (.bvar 0) u.val) :=
    I_full.mem_ofType_Id.2 ⟨uHomSeq[0].disp sUnit ≫ sUnit, hUnit1,
      uHomSeq[0].var sUnit, hv0, uHomSeq[0].disp sUnit ≫ su, hu1,
      uHomSeq[0].var_tp sUnit,
      (Category.assoc _ _ _).trans (congrArg (uHomSeq[0].disp sUnit ≫ ·) su_tp), rfl⟩
  exact I_full.mem_ofType_pi.2 ⟨rfl, sUnit, sUnit_mem_I_full, sUniqUId, hId, rfl⟩

private theorem uniq_u_tp_mem_I_full :
    (uHomSeq.polyPi 0 0).Pi sUniqUId ∈
    I_full.ofType uHomSeq.nilCObj 0 uniq_u.tp := by
  have : Fact (I_full.Wf (checkedAxAxioms uniq_u)) := ⟨I_full_wf_u⟩
  have : Fact (I_full.Wf u.snocAxioms) := ⟨I_full_wf_u⟩
  have h1 : I_full.interpTy uniq_u.wf_tp = I_full.interpTy uniq_u_tp_eq_nf.wf_right :=
    I_full.interpTy_eq uniq_u_tp_eq_nf
  have h2 : I_full.interpTy uniq_u_tp_eq_nf.wf_right = (uHomSeq.polyPi 0 0).Pi sUniqUId :=
    Part.mem_unique (I_full.interpTy_mem uniq_u_tp_eq_nf.wf_right) uniqUExpr_mem_I_full
  exact (h1.trans h2) ▸ I_full.interpTy_mem uniq_u.wf_tp

theorem I_full_wf_of_mem {E : Axioms Lean.Name}
    (hE : ∀ c Al, E c = some Al →
      (c = ``funext ∧ Al.1 = (funext.tp, 1)) ∨
      (c = ``Unit ∧ Al.1 = (Unit.tp, 1)) ∨
      (c = ``u ∧ Al.1 = (u.tp, 0)) ∨
      (c = ``uniq_u ∧ Al.1 = (uniq_u.tp, 0))) :
    I_full.Wf E where
  ax := by
    intro c Al eq
    rcases hE c Al eq with ⟨hc, hAl⟩ | ⟨hc, hAl⟩ | ⟨hc, hAl⟩ | ⟨hc, hAl⟩
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      exact ⟨funextWitness, rfl, FunextCtx.T₀, funext_tp_mem_I_full, funextWitness_tp⟩
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      refine ⟨sUnit', rfl, (uHomSeq.homSucc 0).wkU _, ?_, sUnit'_tp⟩
      unfold Unit
      simp only [Interpretation.ofType, UHomSeq.nilCObj, Part.pure_eq_some]
      exact ⟨⟨rfl, trivial⟩, rfl⟩
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      exact ⟨su, rfl, sUnit, sUnit_mem_I_full, su_tp⟩
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      exact ⟨sUniqU, rfl, _, uniq_u_tp_mem_I_full, sUniqU_tp⟩

theorem I_full_wf_funext : I_full.Wf funext.snocAxioms :=
  I_full_wf_of_mem fun c Al eq => by
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h
    · cases eq; exact Or.inl ⟨h, rfl⟩
    · cases eq

instance : Fact (I_full.Wf funext.snocAxioms) := ⟨I_full_wf_funext⟩

theorem I_full_wf_uniq_u : I_full.Wf uniq_u.snocAxioms :=
  I_full_wf_of_mem fun c Al eq => by
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h1 h2 h3
    · cases eq; exact Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))
    · cases eq; exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
    · cases eq; exact Or.inr (Or.inl ⟨h3, rfl⟩)
    · cases eq

instance : Fact (I_full.Wf uniq_u.snocAxioms) := ⟨I_full_wf_uniq_u⟩

abbrev checkedDefAxioms {E : Axioms Lean.Name} (_ : CheckedDef E) : Axioms Lean.Name := E

theorem I_full_wf_uniq_fn : I_full.Wf (checkedDefAxioms uniq_fn) :=
  I_full_wf_of_mem fun c Al eq => by
    unfold checkedDefAxioms Axioms.snoc at eq
    split_ifs at eq with h1 h2 h3 h4
    · cases eq; exact Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))
    · cases eq; exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
    · cases eq; exact Or.inl ⟨h3, rfl⟩
    · cases eq; exact Or.inr (Or.inl ⟨h4, rfl⟩)
    · cases eq

instance : Fact (I_full.Wf (checkedDefAxioms uniq_fn)) := ⟨I_full_wf_uniq_fn⟩

/-- End-to-end semantic readout witness for `UniTT.funext`. -/
example : I_full.interpTm funext.wf_val = funextWitness := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val I_full funext
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp funextWitness]
  congr 1

/-- End-to-end semantic readout witness for `UniTT.uniq_u`. -/
example : I_full.interpTm uniq_u.wf_val = sUniqU := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val I_full uniq_u
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp sUniqU]
  congr 1

/-- End-to-end Groupoid interpretation of the derived theorem `UniTT.uniq_fn`. -/
def sUniqFn : (𝟙_ Ctx.{4}) ⟶ uHomSeq[1].Tm :=
  I_full.interpTm uniq_fn.wf_val

theorem sUniqFn_tp : sUniqFn ≫ uHomSeq[1].tp = I_full.interpTy uniq_fn.wf_tp :=
  I_full.interpTm_tp uniq_fn.wf_val

end FullGroupoidSemantics

/-! ## Non-vacuity witness for `InternalTheory` on `GroupoidModel.uHomSeq` -/

example : uHomSeq.thyInt.Wf := uHomSeq.thyInt_wf

example : uHomSeq.interpSigInt.Wf uHomSeq.thyInt := uHomSeq.interpSigInt_wf
