import HoTTLean.Frontend.Commands
import HoTTLean.Cubical.CubicalUnivalenceBridge
import HoTTLean.Cubical.CubicalHITsBridge
import HoTTLean.Model.Unstructured.Interpretation

/-!
# End-to-End Cubical HITs (`S¹`, `S²`), Untruncated Univalence & Funext in `Cubical.cubicalUHomSeq`

Establishes **11-axiom joint soundness** of
`{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.rec₀, S1.rec₁, S2, S2.north, S2.south, S2.merid}`
simultaneously in the 4-level cubical sets model `Cubical.cubicalUHomSeq`, and compiles
synthetic higher-dimensional theorems end-to-end into `cSet.{4}` via `interpTm` / `interpTm_tp`:
- `doubleCover : S1 → Type`: the double cover of `S¹` (`base ↦ Bool`, `loop ↦ ua₀ bnot_equiv`),
- `doubleLoop : S1 → S1`: the degree-2 map `base ↦ base`, `loop ↦ loop · loop`,
- `s2Surface : Identity (S2.merid S1.base) (S2.merid S1.base)`: the generating 2-cell of the
  2-sphere `S²` (`ap S2.merid S1.loop`), a genuine 2-dimensional homotopy cell invisible to
  1-truncated models,
- `joint_cubical_hits`: a single closed synthetic term simultaneously exercising all 11 axioms.
-/

declare_theory cubical_hits

noncomputable section

namespace CubicalHITsSemantics

/-! ## 1. Synthetic Untruncated HoTT + Cubical HITs (`S¹` & `S²`) -/

-- Contractibility, fiber, equivalence at level 0.
cubical_hits def isContr₀ (X : Type) : Type :=
  (c : X) × ((x : X) → @Identity X c x)

cubical_hits def fiber₀ (A B : Type) (f : A → B) (b : B) : Type :=
  (a : A) × @Identity B (f a) b

cubical_hits def isEquiv₀ (A B : Type) (f : A → B) : Type :=
  (b : B) → isContr₀ (fiber₀ A B f b)

cubical_hits def Equiv₀ (A B : Type) : Type :=
  (f : A → B) × isEquiv₀ A B f

-- Axiom 1: Dependent function extensionality at level 0.
cubical_hits axiom funext₀₀ :
  (A : Type) → (B : A → Type) → (f g : (a : A) → B a) →
    ((a : A) → @Identity (B a) (f a) (g a)) → @Identity ((a : A) → B a) f g

-- Axiom 2: Untruncated Voevodsky univalence at level 0 (no `isSet` hypothesis!).
cubical_hits axiom ua₀ :
  (A B : Type) → Equiv₀ A B → @Identity Type A B

-- Axioms 3–7: The cubical circle `S¹ : Type 0` and its non-dependent eliminators at levels 0 & 1.
cubical_hits axiom S1 : Type

cubical_hits axiom S1.base : S1

cubical_hits axiom S1.loop : @Identity S1 S1.base S1.base

cubical_hits axiom S1.rec₀ :
  (B : Type) → (b : B) → @Identity B b b → S1 → B

cubical_hits axiom S1.rec₁ :
  (B : Type 1) → (b : B) → @Identity B b b → S1 → B

-- Axioms 8–11: The cubical 2-sphere `S² : Type 0` (2-dimensional HIT!).
cubical_hits axiom S2 : Type

cubical_hits axiom S2.north : S2

cubical_hits axiom S2.south : S2

cubical_hits axiom S2.merid : S1 → @Identity S2 S2.north S2.south

-- Path composition and `ap` at level 0 via Swan's strict `J`.
cubical_hits def trans₀ (A : Type) (a b c : A) (p : @Identity A a b) (q : @Identity A b c) :
    @Identity A a c :=
  @Identity.rec A b (fun x _ => @Identity A a x) p c q

cubical_hits def ap₀ (A B : Type) (f : A → B) (a b : A) (p : @Identity A a b) :
    @Identity B (f a) (f b) :=
  @Identity.rec A a (fun x _ => @Identity B (f a) (f x)) (@Identity.refl B (f a)) b p

-- Boolean negation equivalence & non-trivial univalence path `Bool = Bool`.
cubical_hits def bnot (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) true false b

cubical_hits def bnot_bnot (b : Bool) : @Identity Bool (bnot (bnot b)) b :=
  Bool.rec (motive := fun x => @Identity Bool (bnot (bnot x)) x)
    (@Identity.refl Bool false) (@Identity.refl Bool true) b

cubical_hits def bnot_bnot_funext :
    @Identity (Bool → Bool) (fun b => bnot (bnot b)) (fun b => b) :=
  funext₀₀ Bool (fun _ => Bool) (fun b => bnot (bnot b)) (fun b => b) bnot_bnot

cubical_hits def bnot_fiber_contr (a b : Bool) (h : @Identity Bool (bnot a) b) :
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

cubical_hits def bnot_equiv : Equiv₀ Bool Bool :=
  ⟨bnot, fun b => ⟨⟨bnot b, bnot_bnot b⟩, fun p => bnot_fiber_contr p.1 b p.2⟩⟩

cubical_hits def bool_ua_path : @Identity Type Bool Bool :=
  ua₀ Bool Bool bnot_equiv

-- 1. The double cover of `S¹`: `S¹ → Type 0`, `base ↦ Bool`, `loop ↦ ua₀(bnot_equiv)`.
cubical_hits def doubleCover : S1 → Type :=
  S1.rec₁ Type Bool bool_ua_path

-- 2. The degree-2 map on `S¹`: `S¹ → S¹`, `base ↦ base`, `loop ↦ loop · loop`.
cubical_hits def doubleLoop : S1 → S1 :=
  S1.rec₀ S1 S1.base (trans₀ S1 S1.base S1.base S1.base S1.loop S1.loop)

-- 3. The generating 2-cell (surface loop) of the 2-sphere `S²`: `ap S2.merid S1.loop`!
cubical_hits def s2Surface :
    @Identity (@Identity S2 S2.north S2.south) (S2.merid S1.base) (S2.merid S1.base) :=
  ap₀ S1 (@Identity S2 S2.north S2.south) S2.merid S1.base S1.base S1.loop

-- 4. Joint synthetic theorem simultaneously using ALL 11 axioms!
cubical_hits def joint_cubical_hits :
    (_ : @Identity (Bool → Bool) (fun b => bnot (bnot b)) (fun b => b)) ×
    (_ : S1 → Type) ×
    (_ : S1 → S1) ×
      @Identity (@Identity S2 S2.north S2.south) (S2.merid S1.base) (S2.merid S1.base) :=
  ⟨bnot_bnot_funext, ⟨doubleCover, ⟨doubleLoop, s2Surface⟩⟩⟩

/-! ## 2. 11-Axiom Joint Soundness in `Cubical.cubicalUHomSeq` -/

section Semantics

open SynthLean CategoryTheory MonoidalCategory
open Model Model.UnstructuredUniverse Interpretation
open Cubical

private abbrev axEnv {E : Axioms Lean.Name} (_ : CheckedAx E) : Axioms Lean.Name := E
private abbrev defEnv {E : Axioms Lean.Name} (_ : CheckedDef E) : Axioms Lean.Name := E

/-- Interpretation into `Cubical.cubicalUHomSeq` simultaneously validating all 11 axioms:
    `{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.rec₀, S1.rec₁, S2, S2.north, S2.south, S2.merid}`. -/
def cubicalHitsInterp : Interpretation Lean.Name cubicalUHomSeq where
  ax := fun c l _ =>
    match c, l with
    | ``funext₀₀, 1 => some cubicalFunextWitness
    | ``ua₀, 1 => some cubicalUaWitness
    | ``S1, 1 => some cubicalS1Code
    | ``S1.base, 0 => some cubicalS1BaseWitness
    | ``S1.loop, 0 => some cubicalS1LoopWitness
    | ``S1.rec₀, 1 => some CubicalS1RecCtx.rec₀Witness
    | ``S1.rec₁, 2 => some CubicalS1RecCtx.rec₁Witness
    | ``S2, 1 => some cubicalS2Code
    | ``S2.north, 0 => some cubicalS2NorthWitness
    | ``S2.south, 0 => some cubicalS2SouthWitness
    | ``S2.merid, 0 => some cubicalS2MeridWitness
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

private lemma axioms_snoc_eq_some {E : Axioms Lean.Name} {l : Nat} {c₀ : Lean.Name}
    {T : SynthLean.Expr Lean.Name} {hl : l ≤ univMax} {hcl : T.isClosed 0 = true}
    {c : Lean.Name} {Al} (h : E.snoc l c₀ T hl hcl c = some Al) :
    (c = c₀ ∧ Al.1 = (T, l)) ∨ E c = some Al := by
  simp only [Axioms.snoc] at h
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc, rfl⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private lemma wf_env_S1_base : (axEnv S1.base).Wf :=
  S1.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S1_loop : (axEnv S1.loop).Wf :=
  S1.base.wf_snocAxioms wf_env_S1_base

private lemma wf_env_S2_pole : (axEnv S2.north).Wf :=
  S2.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S2_merid : (axEnv S2.merid).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.south.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'
        have h1 : S2.name ≠ S2.south.name := by decide
        have h2 : S2.name ≠ S2.north.name := by decide
        simp [axEnv, Axioms.snoc, h1, h2]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.north.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'
        have h1 : S2.name ≠ S2.south.name := by decide
        have h2 : S2.name ≠ S2.north.name := by decide
        simp [axEnv, Axioms.snoc, h1, h2]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S2.wf_tp.of_axioms_le (Axioms.empty_le _)
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

theorem funext₀₀_tp_eq_nf :
    axEnv funext₀₀ ∣ [] ⊢[1] funext₀₀.tp ≡ cubicalFunextExpr Lean.Name :=
  prove_ax_tp_eq funext₀₀ (Axioms.empty_wf Lean.Name) (cubicalFunextExpr Lean.Name)

theorem ua₀_tp_eq_nf :
    axEnv ua₀ ∣ [] ⊢[1] ua₀.tp ≡ cubicalUaExpr Lean.Name :=
  prove_ax_tp_eq ua₀ (Axioms.empty_wf Lean.Name) (cubicalUaExpr Lean.Name)

theorem S1_tp_eq_nf :
    axEnv S1 ∣ [] ⊢[1] S1.tp ≡ cubicalS1Expr Lean.Name :=
  prove_ax_tp_eq S1 (Axioms.empty_wf Lean.Name) (cubicalS1Expr Lean.Name)

theorem S1_base_tp_eq_nf :
    axEnv S1.base ∣ [] ⊢[0] S1.base.tp ≡ cubicalS1BaseExpr ``S1 :=
  prove_ax_tp_eq S1.base wf_env_S1_base (cubicalS1BaseExpr ``S1)

theorem S1_loop_tp_eq_nf :
    axEnv S1.loop ∣ [] ⊢[0] S1.loop.tp ≡ cubicalS1LoopExpr ``S1 ``S1.base :=
  prove_ax_tp_eq S1.loop wf_env_S1_loop (cubicalS1LoopExpr ``S1 ``S1.base)

theorem S1_rec₀_tp_eq_nf :
    axEnv S1.rec₀ ∣ [] ⊢[1] S1.rec₀.tp ≡ cubicalS1RecExpr 0 ``S1 :=
  prove_ax_tp_eq S1.rec₀ wf_env_S1_base (cubicalS1RecExpr 0 ``S1)

theorem S1_rec₁_tp_eq_nf :
    axEnv S1.rec₁ ∣ [] ⊢[2] S1.rec₁.tp ≡ cubicalS1RecExpr 1 ``S1 :=
  prove_ax_tp_eq S1.rec₁ wf_env_S1_base (cubicalS1RecExpr 1 ``S1)

theorem S2_tp_eq_nf :
    axEnv S2 ∣ [] ⊢[1] S2.tp ≡ cubicalS2Expr Lean.Name :=
  prove_ax_tp_eq S2 (Axioms.empty_wf Lean.Name) (cubicalS2Expr Lean.Name)

theorem S2_north_tp_eq_nf :
    axEnv S2.north ∣ [] ⊢[0] S2.north.tp ≡ cubicalS2PoleExpr ``S2 :=
  prove_ax_tp_eq S2.north wf_env_S2_pole (cubicalS2PoleExpr ``S2)

theorem S2_south_tp_eq_nf :
    axEnv S2.south ∣ [] ⊢[0] S2.south.tp ≡ cubicalS2PoleExpr ``S2 :=
  prove_ax_tp_eq S2.south wf_env_S2_pole (cubicalS2PoleExpr ``S2)

theorem S2_merid_tp_eq_nf :
    axEnv S2.merid ∣ [] ⊢[0] S2.merid.tp ≡ cubicalS2MeridExpr ``S1 ``S2 ``S2.north ``S2.south :=
  prove_ax_tp_eq S2.merid wf_env_S2_merid (cubicalS2MeridExpr ``S1 ``S2 ``S2.north ``S2.south)

private lemma cubicalHitsInterp_mem_of_eqTp {E : Axioms Lean.Name}
    (hE : cubicalHitsInterp.Wf E)
    {l : Nat} {hl : l < cubicalUHomSeq.length + 1}
    {T₁ T₂ : SynthLean.Expr Lean.Name} (heq : E ∣ [] ⊢[l] T₁ ≡ T₂)
    {sT : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Ty}
    (hmem : sT ∈ cubicalHitsInterp.ofType cubicalUHomSeq.nilCObj l T₂ hl) :
    sT ∈ cubicalHitsInterp.ofType cubicalUHomSeq.nilCObj l T₁ hl := by
  have : Fact (cubicalHitsInterp.Wf E) := ⟨hE⟩
  have h1 : cubicalHitsInterp.interpTy heq.wf_left =
      cubicalHitsInterp.interpTy heq.wf_right :=
    cubicalHitsInterp.interpTy_eq heq
  have h2 : cubicalHitsInterp.interpTy heq.wf_right = sT :=
    Part.mem_unique (cubicalHitsInterp.interpTy_mem heq.wf_right) hmem
  exact (h1.trans h2) ▸ cubicalHitsInterp.interpTy_mem heq.wf_left

private theorem cubicalHitsInterp_wf_empty : cubicalHitsInterp.Wf (Axioms.empty Lean.Name) :=
  ⟨by simp [Axioms.empty]⟩

private lemma cubical_univ0_mem :
    (cubicalUHomSeq.homSucc 0).wkU cubicalUHomSeq.nilCObj.1 ∈
      cubicalHitsInterp.ofType cubicalUHomSeq.nilCObj 1 (.univ 0) :=
  cubicalHitsInterp.mem_ofType_univ.2 ⟨rfl, rfl⟩

private theorem cubicalHitsInterp_wf_S1 : cubicalHitsInterp.Wf (axEnv S1.base) := by
  refine ⟨fun c Al h => ?_⟩
  rcases Al with ⟨⟨A, l⟩, hcl, hl⟩
  rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty S1_tp_eq_nf
      cubical_univ0_mem
    exact ⟨cubicalS1Code, rfl, (cubicalUHomSeq.homSucc 0).wkU _, hT, cubicalS1Code_tp⟩
  · cases h

private theorem cubicalHitsInterp_wf_S1_base : cubicalHitsInterp.Wf (axEnv S1.loop) := by
  refine ⟨fun c Al h => ?_⟩
  rcases Al with ⟨⟨A, l⟩, hcl, hl⟩
  rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S1 S1_base_tp_eq_nf
      (cubicalS1Base_mem_ofType cubicalHitsInterp rfl)
    exact ⟨cubicalS1BaseWitness, rfl, cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1, hT, cubicalS1BaseWitness_tp⟩
  · exact cubicalHitsInterp_wf_S1.1 h

private theorem cubicalHitsInterp_wf_S2 : cubicalHitsInterp.Wf (axEnv S2.north) := by
  refine ⟨fun c Al h => ?_⟩
  rcases Al with ⟨⟨A, l⟩, hcl, hl⟩
  rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty S2_tp_eq_nf
      cubical_univ0_mem
    exact ⟨cubicalS2Code, rfl, (cubicalUHomSeq.homSucc 0).wkU _, hT, cubicalS2Code_tp⟩
  · cases h

private theorem cubicalHitsInterp_wf_meridEnv : cubicalHitsInterp.Wf (axEnv S2.merid) := by
  refine ⟨fun c Al h => ?_⟩
  rcases Al with ⟨⟨A, l⟩, hcl, hl⟩
  rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S2 S2_south_tp_eq_nf
      (cubicalS2_mem_ofType cubicalHitsInterp rfl)
    exact ⟨cubicalS2SouthWitness, rfl, cubicalS2Ty cubicalUHomSeq.nilCObj.1, hT, cubicalS2SouthWitness_tp⟩
  · rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S2 S2_north_tp_eq_nf
        (cubicalS2_mem_ofType cubicalHitsInterp rfl)
      exact ⟨cubicalS2NorthWitness, rfl, cubicalS2Ty cubicalUHomSeq.nilCObj.1, hT, cubicalS2NorthWitness_tp⟩
    · rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
      · cases hAl
        have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty S2_tp_eq_nf
          cubical_univ0_mem
        exact ⟨cubicalS2Code, rfl, (cubicalUHomSeq.homSucc 0).wkU _, hT, cubicalS2Code_tp⟩
      · rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
        · cases hAl
          have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty S1_tp_eq_nf
            cubical_univ0_mem
          exact ⟨cubicalS1Code, rfl, (cubicalUHomSeq.homSucc 0).wkU _, hT, cubicalS1Code_tp⟩
        · cases h

private theorem cubicalHitsInterp_wf_of_mem {E : Axioms Lean.Name}
    (hmem : ∀ c Al, E c = some Al →
      (c = ``funext₀₀ ∧ Al.1 = (funext₀₀.tp, 1)) ∨
      (c = ``ua₀ ∧ Al.1 = (ua₀.tp, 1)) ∨
      (c = ``S1 ∧ Al.1 = (S1.tp, 1)) ∨
      (c = ``S1.base ∧ Al.1 = (S1.base.tp, 0)) ∨
      (c = ``S1.loop ∧ Al.1 = (S1.loop.tp, 0)) ∨
      (c = ``S1.rec₀ ∧ Al.1 = (S1.rec₀.tp, 1)) ∨
      (c = ``S1.rec₁ ∧ Al.1 = (S1.rec₁.tp, 2)) ∨
      (c = ``S2 ∧ Al.1 = (S2.tp, 1)) ∨
      (c = ``S2.north ∧ Al.1 = (S2.north.tp, 0)) ∨
      (c = ``S2.south ∧ Al.1 = (S2.south.tp, 0)) ∨
      (c = ``S2.merid ∧ Al.1 = (S2.merid.tp, 0))) :
    cubicalHitsInterp.Wf E := by
  refine ⟨fun c Al hE => ?_⟩
  rcases Al with ⟨⟨A, l⟩, hcl, hl⟩
  rcases hmem c ⟨(A, l), hcl, hl⟩ hE with
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty funext₀₀_tp_eq_nf
      (cubicalFunextT₀_mem_ofType cubicalHitsInterp)
    exact ⟨cubicalFunextWitness, rfl, CubicalFunextCtx.T₀, hT, cubicalFunextWitness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty ua₀_tp_eq_nf
      (cubicalUaT₀_mem_ofType cubicalHitsInterp)
    exact ⟨cubicalUaWitness, rfl, CubicalUaCtx.T₀, hT, cubicalUaWitness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty S1_tp_eq_nf
      cubical_univ0_mem
    exact ⟨cubicalS1Code, rfl, (cubicalUHomSeq.homSucc 0).wkU _, hT, cubicalS1Code_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S1 S1_base_tp_eq_nf
      (cubicalS1Base_mem_ofType cubicalHitsInterp rfl)
    exact ⟨cubicalS1BaseWitness, rfl, cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1, hT, cubicalS1BaseWitness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S1_base S1_loop_tp_eq_nf
      (cubicalS1Loop_mem_ofType cubicalHitsInterp rfl rfl)
    exact ⟨cubicalS1LoopWitness, rfl, _, hT, cubicalS1LoopWitness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S1 S1_rec₀_tp_eq_nf
      (cubicalS1Rec₀_mem_ofType cubicalHitsInterp rfl)
    exact ⟨CubicalS1RecCtx.rec₀Witness, rfl, CubicalS1RecCtx.T₀₀, hT, CubicalS1RecCtx.rec₀Witness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S1 S1_rec₁_tp_eq_nf
      (cubicalS1Rec₁_mem_ofType cubicalHitsInterp rfl)
    exact ⟨CubicalS1RecCtx.rec₁Witness, rfl, CubicalS1RecCtx.T₀₁, hT, CubicalS1RecCtx.rec₁Witness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_empty S2_tp_eq_nf
      cubical_univ0_mem
    exact ⟨cubicalS2Code, rfl, (cubicalUHomSeq.homSucc 0).wkU _, hT, cubicalS2Code_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S2 S2_north_tp_eq_nf
      (cubicalS2_mem_ofType cubicalHitsInterp rfl)
    exact ⟨cubicalS2NorthWitness, rfl, cubicalS2Ty cubicalUHomSeq.nilCObj.1, hT, cubicalS2NorthWitness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_S2 S2_south_tp_eq_nf
      (cubicalS2_mem_ofType cubicalHitsInterp rfl)
    exact ⟨cubicalS2SouthWitness, rfl, cubicalS2Ty cubicalUHomSeq.nilCObj.1, hT, cubicalS2SouthWitness_tp⟩
  · cases hAl
    have hT := cubicalHitsInterp_mem_of_eqTp cubicalHitsInterp_wf_meridEnv S2_merid_tp_eq_nf
      (cubicalS2Merid_mem_ofType cubicalHitsInterp rfl rfl rfl rfl)
    exact ⟨cubicalS2MeridWitness, rfl, _, hT, cubicalS2MeridWitness_tp⟩

/-- Joint 11-axiom environment of `joint_cubical_hits`. -/
abbrev cubicalHitsAllAxioms : Axioms Lean.Name := defEnv joint_cubical_hits

local macro "close_hit_mem" h:ident : tactic =>
  `(tactic| (
    simp only [Axioms.snoc, Axioms.empty] at $h:ident
    split_ifs at $h:ident <;> cases $h:ident <;> subst_vars <;>
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))
  ))

/-- **11-axiom joint soundness** of
    `{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.rec₀, S1.rec₁, S2, S2.north, S2.south, S2.merid}`
    simultaneously in `Cubical.cubicalUHomSeq`! -/
theorem cubicalHitsInterp_wf_all : cubicalHitsInterp.Wf cubicalHitsAllAxioms :=
  cubicalHitsInterp_wf_of_mem fun c Al h => by close_hit_mem h

theorem cubicalHitsInterp_wf_doubleCover : cubicalHitsInterp.Wf (defEnv doubleCover) :=
  cubicalHitsInterp_wf_of_mem fun c Al h => by close_hit_mem h

theorem cubicalHitsInterp_wf_doubleLoop : cubicalHitsInterp.Wf (defEnv doubleLoop) :=
  cubicalHitsInterp_wf_of_mem fun c Al h => by close_hit_mem h

theorem cubicalHitsInterp_wf_s2Surface : cubicalHitsInterp.Wf (defEnv s2Surface) :=
  cubicalHitsInterp_wf_of_mem fun c Al h => by close_hit_mem h

local instance : Fact (cubicalHitsInterp.Wf (defEnv doubleCover)) :=
  ⟨cubicalHitsInterp_wf_doubleCover⟩

local instance : Fact (cubicalHitsInterp.Wf (defEnv doubleLoop)) :=
  ⟨cubicalHitsInterp_wf_doubleLoop⟩

local instance : Fact (cubicalHitsInterp.Wf (defEnv s2Surface)) :=
  ⟨cubicalHitsInterp_wf_s2Surface⟩

local instance : Fact (cubicalHitsInterp.Wf (defEnv joint_cubical_hits)) :=
  ⟨cubicalHitsInterp_wf_all⟩

/-! ## 3. End-to-End Compiled Morphisms in `Cubical.cubicalUHomSeq` -/

-- 1. Double cover of `S¹`: `S¹ → Type 0` (`base ↦ Bool`, `loop ↦ ua₀ bnot_equiv`)
def cubical_doubleCover :=
  cubicalHitsInterp.interpTm doubleCover.wf_val

theorem cubical_doubleCover_tp :
    cubical_doubleCover ≫ cubicalUHomSeq[1].tp =
      cubicalHitsInterp.interpTy doubleCover.wf_tp :=
  cubicalHitsInterp.interpTm_tp doubleCover.wf_val

-- 2. Degree-2 map on `S¹`: `S¹ → S¹` (`base ↦ base`, `loop ↦ loop · loop`)
def cubical_doubleLoop :=
  cubicalHitsInterp.interpTm doubleLoop.wf_val

theorem cubical_doubleLoop_tp :
    cubical_doubleLoop ≫ cubicalUHomSeq[0].tp =
      cubicalHitsInterp.interpTy doubleLoop.wf_tp :=
  cubicalHitsInterp.interpTm_tp doubleLoop.wf_val

-- 3. Generating 2-cell of the 2-sphere `S²`: `ap S2.merid S1.loop`
def cubical_s2Surface :=
  cubicalHitsInterp.interpTm s2Surface.wf_val

theorem cubical_s2Surface_tp :
    cubical_s2Surface ≫ cubicalUHomSeq[0].tp =
      cubicalHitsInterp.interpTy s2Surface.wf_tp :=
  cubicalHitsInterp.interpTm_tp s2Surface.wf_val

-- 3. Joint 11-axiom theorem compiled into `Cubical.cubicalUHomSeq`
def cubical_joint_hits :=
  cubicalHitsInterp.interpTm joint_cubical_hits.wf_val

theorem cubical_joint_hits_tp :
    cubical_joint_hits ≫ cubicalUHomSeq[1].tp =
      cubicalHitsInterp.interpTy joint_cubical_hits.wf_tp :=
  cubicalHitsInterp.interpTm_tp joint_cubical_hits.wf_val

end Semantics

end CubicalHITsSemantics

end
