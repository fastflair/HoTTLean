import HoTTLean.Frontend.Commands
import HoTTLean.Cubical.CubicalFunextBridge
import HoTTLean.Cubical.CubicalUnivalenceBridge
import HoTTLean.Model.Unstructured.Interpretation

/-!
# End-to-End Untruncated Univalence & Function Extensionality in `Cubical.cubicalUHomSeq`

Establishes joint soundness of `{funext₀₀, ua₀}` — dependent function extensionality
and **untruncated** Voevodsky univalence `∀ (A B : Type 0), Equiv₀ A B → Identity (Type 0) A B`
(with NO `isSet` hypothesis!) — in the 4-level cubical sets model `Cubical.cubicalUHomSeq`.

Compiles synthetic univalent proofs end-to-end into `cSet.{4}` via `interpTm` / `interpTm_tp`:
- `bnot_bnot_funext`: `Identity (Bool → Bool) (fun b => bnot (bnot b)) (fun b => b)` via `funext₀₀`,
- `bnot_isEquiv` & `bool_ua_path`: `Identity (Type 0) Bool Bool` via untruncated `ua₀`,
- `transport_bool_ua`: transporting along `bool_ua_path` via Andrew Swan's strict `J`,
- `joint_funext_ua`: a single synthetic theorem simultaneously using BOTH `funext₀₀` and `ua₀`.
-/

declare_theory cubical_hott

noncomputable section

namespace CubicalUnivalenceSemantics

/-! ## 1. Synthetic Untruncated HoTT Definitions & Axioms -/

-- Contractibility at level 0.
cubical_hott def isContr₀ (X : Type) : Type :=
  (c : X) × ((x : X) → @Identity X c x)

-- Homotopy fiber at level 0.
cubical_hott def fiber₀ (A B : Type) (f : A → B) (b : B) : Type :=
  (a : A) × @Identity B (f a) b

-- Contractible-fiber equivalence predicate at level 0.
cubical_hott def isEquiv₀ (A B : Type) (f : A → B) : Type :=
  (b : B) → isContr₀ (fiber₀ A B f b)

-- Type of equivalences at level 0.
cubical_hott def Equiv₀ (A B : Type) : Type :=
  (f : A → B) × isEquiv₀ A B f

-- Dependent function extensionality at level 0.
cubical_hott axiom funext₀₀ :
  (A : Type) → (B : A → Type) → (f g : (a : A) → B a) →
    ((a : A) → @Identity (B a) (f a) (g a)) → @Identity ((a : A) → B a) f g

-- Untruncated univalence at level 0 (no `isSet` hypothesis!).
cubical_hott axiom ua₀ :
  (A B : Type) → Equiv₀ A B → @Identity Type A B

-- Transport along a path in `Type 0` via strict `J`.
cubical_hott def transport₀ (A B : Type) (p : @Identity Type A B) (a : A) : B :=
  @Identity.rec Type A (fun X _ => X) a B p

-- Boolean negation and its involutivity.
cubical_hott def bnot (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) true false b

cubical_hott def bnot_bnot (b : Bool) : @Identity Bool (bnot (bnot b)) b :=
  Bool.rec (motive := fun x => @Identity Bool (bnot (bnot x)) x)
    (@Identity.refl Bool false) (@Identity.refl Bool true) b

-- Function extensionality witness: `(fun b => bnot (bnot b)) = (fun b => b)`.
cubical_hott def bnot_bnot_funext :
    @Identity (Bool → Bool) (fun b => bnot (bnot b)) (fun b => b) :=
  funext₀₀ Bool (fun _ => Bool) (fun b => bnot (bnot b)) (fun b => b) bnot_bnot

-- Synthetic proof that `bnot : Bool → Bool` is a contractible-fiber equivalence.
cubical_hott def bnot_fiber_contr (a b : Bool) (h : @Identity Bool (bnot a) b) :
    @Identity (fiber₀ Bool Bool bnot b) ⟨bnot b, bnot_bnot b⟩ ⟨a, h⟩ :=
  @Identity.rec Bool (bnot a)
    (fun b' h' => @Identity (fiber₀ Bool Bool bnot b') ⟨bnot b', bnot_bnot b'⟩ ⟨a, h'⟩)
    (Bool.rec
      (motive := fun x =>
        @Identity (fiber₀ Bool Bool bnot (bnot x))
          ⟨bnot (bnot x), bnot_bnot (bnot x)⟩ ⟨x, @Identity.refl Bool (bnot x)⟩)
      (@Identity.refl (fiber₀ Bool Bool bnot true) ⟨false, @Identity.refl Bool true⟩)
      (@Identity.refl (fiber₀ Bool Bool bnot false) ⟨true, @Identity.refl Bool false⟩)
      a)
    b h

cubical_hott def bnot_isEquiv : isEquiv₀ Bool Bool bnot :=
  fun b => ⟨⟨bnot b, bnot_bnot b⟩, fun p => bnot_fiber_contr p.1 b p.2⟩

cubical_hott def bnot_equiv : Equiv₀ Bool Bool :=
  ⟨bnot, bnot_isEquiv⟩

-- Non-trivial path `Bool = Bool` in `Type 0` from untruncated univalence `ua₀`.
cubical_hott def bool_ua_path : @Identity Type Bool Bool :=
  ua₀ Bool Bool bnot_equiv

-- Transporting along `bool_ua_path` via strict `J`.
cubical_hott def transport_bool_ua (b : Bool) : Bool :=
  transport₀ Bool Bool bool_ua_path b

-- Joint synthetic theorem simultaneously using BOTH `funext₀₀` and `ua₀`.
cubical_hott def joint_funext_ua :
    (_ : @Identity (Bool → Bool) (fun b => bnot (bnot b)) (fun b => b)) ×
      @Identity Type Bool Bool :=
  ⟨bnot_bnot_funext, bool_ua_path⟩

/-! ## 2. Joint Interpretation & Kernel-Checked Type Equalities -/

section Semantics

open SynthLean CategoryTheory MonoidalCategory
open Model Model.UnstructuredUniverse Interpretation
open Cubical

private abbrev axEnv {E : Axioms Lean.Name} (_ : CheckedAx E) : Axioms Lean.Name := E
private abbrev defEnv {E : Axioms Lean.Name} (_ : CheckedDef E) : Axioms Lean.Name := E

/-- Interpretation into `Cubical.cubicalUHomSeq` simultaneously validating `funext₀₀` and `ua₀`. -/
def cubicalHottInterp : Interpretation Lean.Name cubicalUHomSeq where
  ax := fun c l _ =>
    match c, l with
    | ``funext₀₀, 1 => some cubicalFunextWitness
    | ``ua₀, 1 => some cubicalUaWitness
    | _, _ => none

open Lean Elab Term Qq SynthLean in
local elab "prove_ax_tp_eq" axStx:term:max wfStx:term:max eTargetStx:term:max : term => do
  let ax ← elabTerm axStx none
  let axTy : Q(Type) ← Meta.whnf (← Meta.inferType ax)
  let ~q(@CheckedAx Lean.Name $E) := axTy | throwError "expected CheckedAx Lean.Name, got {axTy}"
  let wfE : Q(Axioms.Wf $E) ← elabTerm wfStx (some q(Axioms.Wf $E))
  let lExpr : Q(Nat) ← Meta.withTransparency .all <| Meta.reduce (← Meta.mkAppM ``CheckedAx.l #[ax])
  let tp : Q(Expr Lean.Name) ← Meta.mkAppM ``CheckedAx.tp #[ax]
  let v1 : Q(Val Lean.Name) ← Meta.whnf (← Meta.mkAppM ``CheckedAx.nfTp #[ax])
  let t1 : Q(ValEqTp $E [] $lExpr $v1 $tp) ← Meta.mkAppM ``CheckedAx.wf_nfTp #[ax]
  let e2orig : Q(Expr Lean.Name) ← elabTerm eTargetStx (some q(Expr Lean.Name))
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := E) wfE q([]) lExpr e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t2' : Q(ValEqTp $E [] $lExpr $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := $E) (Γ := []) (l := $lExpr)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(EqTp $E [] $lExpr $tp (Expr.subst Expr.bvar $e2nf)) :=
    q($eq (E := $E) (Γ := []) (l := $lExpr)
      (T := $tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(EqTp $E [] $lExpr $tp $e2nf) :=
    q(Eq.mp (congrArg (fun U => EqTp $E [] $lExpr $tp U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(EqTp $E [] $lExpr $tp $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

theorem funext₀₀_tp_eq_nf :
    axEnv funext₀₀ ∣ [] ⊢[1] funext₀₀.tp ≡ cubicalFunextExpr Lean.Name :=
  prove_ax_tp_eq funext₀₀ (Axioms.empty_wf Lean.Name) (cubicalFunextExpr Lean.Name)

theorem ua₀_tp_eq_nf :
    axEnv ua₀ ∣ [] ⊢[1] ua₀.tp ≡ cubicalUaExpr Lean.Name :=
  prove_ax_tp_eq ua₀ (Axioms.empty_wf Lean.Name) (cubicalUaExpr Lean.Name)

/-! ## 3. Joint Soundness of `{funext₀₀, ua₀}` in `Cubical.cubicalUHomSeq` -/

private lemma axioms_snoc_eq_some {E : Axioms Lean.Name} {l : Nat} {c₀ : Lean.Name}
    {T : SynthLean.Expr Lean.Name} {hl : l ≤ univMax} {hcl : T.isClosed 0 = true}
    {c : Lean.Name} {Al} (h : E.snoc l c₀ T hl hcl c = some Al) :
    (c = c₀ ∧ Al.1 = (T, l)) ∨ E c = some Al := by
  simp only [Axioms.snoc] at h
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc, rfl⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private lemma cubicalHottInterp_mem_of_eqTp {E : Axioms Lean.Name}
    (hE : cubicalHottInterp.Wf E)
    {l : Nat} {hl : l < cubicalUHomSeq.length + 1}
    {T₁ T₂ : SynthLean.Expr Lean.Name} (heq : E ∣ [] ⊢[l] T₁ ≡ T₂)
    {sT : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Ty}
    (hmem : sT ∈ cubicalHottInterp.ofType cubicalUHomSeq.nilCObj l T₂ hl) :
    sT ∈ cubicalHottInterp.ofType cubicalUHomSeq.nilCObj l T₁ hl := by
  have : Fact (cubicalHottInterp.Wf E) := ⟨hE⟩
  have h1 : cubicalHottInterp.interpTy heq.wf_left =
      cubicalHottInterp.interpTy heq.wf_right :=
    cubicalHottInterp.interpTy_eq heq
  have h2 : cubicalHottInterp.interpTy heq.wf_right = sT :=
    Part.mem_unique (cubicalHottInterp.interpTy_mem heq.wf_right) hmem
  exact (h1.trans h2) ▸ cubicalHottInterp.interpTy_mem heq.wf_left

private theorem cubicalHottInterp_wf_of_mem {E : Axioms Lean.Name}
    (hmem : ∀ c Al, E c = some Al →
      (c = ``funext₀₀ ∧ Al.1 = (funext₀₀.tp, 1)) ∨
      (c = ``ua₀ ∧ Al.1 = (ua₀.tp, 1))) :
    cubicalHottInterp.Wf E := by
  refine ⟨fun c Al hE => ?_⟩
  rcases Al with ⟨⟨A, l⟩, hcl, hl⟩
  rcases hmem c ⟨(A, l), hcl, hl⟩ hE with ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩
  · cases hAl
    have hwf : cubicalHottInterp.Wf (axEnv funext₀₀) := ⟨by simp [Axioms.empty]⟩
    have hT₀ := cubicalHottInterp_mem_of_eqTp hwf funext₀₀_tp_eq_nf
      (cubicalFunextT₀_mem_ofType cubicalHottInterp)
    exact ⟨cubicalFunextWitness, rfl, CubicalFunextCtx.T₀, hT₀, cubicalFunextWitness_tp⟩
  · cases hAl
    have hwf : cubicalHottInterp.Wf (axEnv ua₀) := ⟨by simp [Axioms.empty]⟩
    have hT₀ := cubicalHottInterp_mem_of_eqTp hwf ua₀_tp_eq_nf
      (cubicalUaT₀_mem_ofType cubicalHottInterp)
    exact ⟨cubicalUaWitness, rfl, CubicalUaCtx.T₀, hT₀, cubicalUaWitness_tp⟩

/-- Joint axiom environment containing both `funext₀₀` and `ua₀`. -/
abbrev cubicalHottAllAxioms : Axioms Lean.Name := defEnv joint_funext_ua

/-- Joint soundness of `{funext₀₀, ua₀}` simultaneously in `Cubical.cubicalUHomSeq`. -/
theorem cubicalHottInterp_wf_all : cubicalHottInterp.Wf cubicalHottAllAxioms :=
  cubicalHottInterp_wf_of_mem fun c Al h => by
    rcases axioms_snoc_eq_some h with h | h
    · exact Or.inr h
    · rcases axioms_snoc_eq_some h with h | h
      · exact Or.inl h
      · cases h

/-- Well-formedness on `bnot_bnot_funext`'s exact dependency environment. -/
theorem cubicalHottInterp_wf_funext : cubicalHottInterp.Wf (defEnv bnot_bnot_funext) :=
  cubicalHottInterp_wf_of_mem fun c Al h => by
    rcases axioms_snoc_eq_some h with h | h
    · exact Or.inl h
    · cases h

/-- Well-formedness on `bool_ua_path`'s exact dependency environment. -/
theorem cubicalHottInterp_wf_ua : cubicalHottInterp.Wf (defEnv bool_ua_path) :=
  cubicalHottInterp_wf_of_mem fun c Al h => by
    rcases axioms_snoc_eq_some h with h | h
    · exact Or.inr h
    · cases h

local instance : Fact (cubicalHottInterp.Wf (defEnv bnot_bnot_funext)) :=
  ⟨cubicalHottInterp_wf_funext⟩

local instance : Fact (cubicalHottInterp.Wf (defEnv bool_ua_path)) :=
  ⟨cubicalHottInterp_wf_ua⟩

local instance : Fact (cubicalHottInterp.Wf (defEnv transport_bool_ua)) :=
  ⟨cubicalHottInterp_wf_ua⟩

local instance : Fact (cubicalHottInterp.Wf (defEnv joint_funext_ua)) :=
  ⟨cubicalHottInterp_wf_all⟩

/-! ## 4. End-to-End Compiled Morphisms in `Cubical.cubicalUHomSeq` -/

-- 1. Function extensionality: `funext₀₀` compiled into `cSet.{4}`
def cubical_bnot_bnot_funext :=
  cubicalHottInterp.interpTm bnot_bnot_funext.wf_val

theorem cubical_bnot_bnot_funext_tp :
    cubical_bnot_bnot_funext ≫ cubicalUHomSeq[0].tp =
      cubicalHottInterp.interpTy bnot_bnot_funext.wf_tp :=
  cubicalHottInterp.interpTm_tp bnot_bnot_funext.wf_val

-- 2. Untruncated univalence: `ua₀ Bool Bool bnot_equiv` compiled into `cSet.{4}`
def cubical_bool_ua_path :=
  cubicalHottInterp.interpTm bool_ua_path.wf_val

theorem cubical_bool_ua_path_tp :
    cubical_bool_ua_path ≫ cubicalUHomSeq[1].tp =
      cubicalHottInterp.interpTy bool_ua_path.wf_tp :=
  cubicalHottInterp.interpTm_tp bool_ua_path.wf_val

-- 3. Transport along `bool_ua_path` via Andrew Swan's strict `J`
def cubical_transport_bool_ua :=
  cubicalHottInterp.interpTm transport_bool_ua.wf_val

theorem cubical_transport_bool_ua_tp :
    cubical_transport_bool_ua ≫ cubicalUHomSeq[0].tp =
      cubicalHottInterp.interpTy transport_bool_ua.wf_tp :=
  cubicalHottInterp.interpTm_tp transport_bool_ua.wf_val

-- 4. Joint theorem using BOTH `funext₀₀` and `ua₀` simultaneously
def cubical_joint_funext_ua :=
  cubicalHottInterp.interpTm joint_funext_ua.wf_val

theorem cubical_joint_funext_ua_tp :
    cubical_joint_funext_ua ≫ cubicalUHomSeq[1].tp =
      cubicalHottInterp.interpTy joint_funext_ua.wf_tp :=
  cubicalHottInterp.interpTm_tp joint_funext_ua.wf_val

end Semantics

end CubicalUnivalenceSemantics

end
