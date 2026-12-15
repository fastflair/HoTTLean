module

public import HoTTLean.Cubical.FaceCompact
public import HoTTLean.Cubical.PiSigma

/-!
# Universal CCHM Fibrant Replacement (`FibRepl`)

Given any Hofmann–Streicher presheaf family `X : HSFam.{0} I`, this module constructs
its universal Kan-fibrant replacement `fibReplFam X : FibFam.{0} I` as the sequential
colimit (`SeqHSFam.colim`) of an $\omega$-chain `fibStage X n` that freely adjoins
formal CCHM Kan compositions `hcomp` on genuine natural tubes:

1. `RawStep A f` — formal `incl a` and `hcomp g hg φ u a₀ hagree` over `A : HSFam.{0} I`,
   with strict functorial restriction `RawStep.restr` (`restr_id`, `restr_comp`).
2. `oneStepHSFam A extra hextra` — quotient of `RawStep A` by `StepRel.face` (on `φ = ⊤`,
   `hcomp` reduces to `incl (u.at1 (𝟙 J))`) and an arbitrary restriction-stable relation
   `extra`.
3. `fibStage X n` — $\omega$-chain where stage `n + 2` enforces `incl (hcomp_n u a₀) =
   hcomp_{n+1} (step_n ∘ u) (step_n a₀)` so that `CompStruct.comp` on the colimit is
   completely independent of the lifted stage `N` (giving exact `comp_natural`).
4. `fibReplFam X : FibFam.{0} I` — Kan-fibrant replacement via `SeqHSFam.liftOpenBox`.
5. `fibReplEta X` — canonical natural map `X → (fibReplFam X).fam`.
6. **Non-dependent eliminator `fibReplRec`** into any `Y : FibFam.{u} I` (any universe `u`,
   including `fibU` at `u = 1`!) with strict β-rule `fibReplRec_eta`.
7. **Dependent eliminator `fibReplInd`** into any `P : DepFibFam.{0} (fibReplFam X).fam`
   with strict β-rule `fibReplInd_eta`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace Cubical

open CategoryTheory

universe u

/-! ## 1. Auxiliary `cubeLift` and `Tube` Lemmas -/

private theorem cubeLift_id_eq (J : CubeCat) :
    cubeLift (𝟙 J) = 𝟙 (CubeCat.prod J CubeCat.one) := by
  apply CubeCat.prod_hom_ext
  · change cubeLift (𝟙 J) ≫ CubeCat.wk J = 𝟙 (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J
    rw [cubeLift_wk, Category.comp_id, Category.id_comp]
  · rw [Category.id_comp]
    exact CubeCat.pair_snd ..

private theorem cubeLift_comp_eq {L K J : CubeCat} (h : L ⟶ K) (f : K ⟶ J) :
    cubeLift h ≫ cubeLift f = cubeLift (h ≫ f) := by
  apply CubeCat.prod_hom_ext
  · change (cubeLift h ≫ cubeLift f) ≫ CubeCat.wk J = cubeLift (h ≫ f) ≫ CubeCat.wk J
    rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc, cubeLift_wk]
  · have h1 : cubeLift f ≫ CubeCat.snd J CubeCat.one = CubeCat.snd K CubeCat.one := CubeCat.pair_snd ..
    have h2 : cubeLift h ≫ CubeCat.snd K CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
    have h3 : cubeLift (h ≫ f) ≫ CubeCat.snd J CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
    rw [Category.assoc, h1, h2, h3]

private theorem face_subst_id_eq {J : CubeCat} (φ : Face J.dim) :
    Face.subst (𝟙 J) φ = φ := by
  ext ρ
  exact congrArg φ.1 (funext fun i => K3.eval_var i ρ)

private theorem face_subst_comp_eq {L K J : CubeCat} (h : L ⟶ K) (f : K ⟶ J) (φ : Face J.dim) :
    Face.subst h (Face.subst f φ) = Face.subst (h ≫ f) φ := by
  ext ρ
  exact congrArg φ.1 (funext fun i => (K3.eval_subst h (f i) ρ).symm)

/-- Map a tube along a natural family map `F : A → B`. -/
def mapTube {I J : CubeCat} {A : HSFam.{0} I} {B : HSFam.{u} I}
    (F : ∀ {K : CubeCat} (f : K ⟶ I), A.fiber f → B.fiber f)
    (hF : ∀ {L K : CubeCat} (h : L ⟶ K) (f : K ⟶ I) (a : A.fiber f),
      B.restr h f (F f a) = F (h ≫ f) (A.restr h f a))
    {g : CubeCat.prod J CubeCat.one ⟶ I} {φ : Face J.dim} (u : Tube A g φ) :
    Tube B g φ where
  val σ hσ := F _ (u.val σ hσ)
  nat h σ hσ := by rw [hF, u.nat]; rfl

theorem mapTube_pull {I K J : CubeCat} {A : HSFam.{0} I} {B : HSFam.{u} I}
    (F : ∀ {L : CubeCat} (f : L ⟶ I), A.fiber f → B.fiber f)
    (hF : ∀ {M L : CubeCat} (h : M ⟶ L) (f : L ⟶ I) (a : A.fiber f),
      B.restr h f (F f a) = F (h ≫ f) (A.restr h f a))
    (σ : K ⟶ J) {g : CubeCat.prod J CubeCat.one ⟶ I} {φ : Face J.dim} (u : Tube A g φ) :
    Tube.pull σ (mapTube F hF u) = mapTube F hF (Tube.pull σ u) := by
  ext L τ hτ
  rfl

/-! ## 2. One-Step Formal `hcomp` Construction -/

/-- Raw elements of one step of fibrant replacement over `A : HSFam.{0} I`.
    `f : J ⟶ I` is a parameter (not an index) so restriction and elimination require no
    dependent index-matching. -/
inductive RawStep {I : CubeCat} (A : HSFam.{0} I) {J : CubeCat} (f : J ⟶ I) : Type 0
  | incl (a : A.fiber f) : RawStep A f
  | hcomp (g : CubeCat.prod J CubeCat.one ⟶ I) (hg : CubeCat.face1 J ≫ g = f)
      (φ : Face J.dim) (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
      (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
      RawStep A f

namespace RawStep

/-- Restriction of a `RawStep` along `σ : K ⟶ J`. -/
def restr {I K J : CubeCat} {A : HSFam.{0} I} (σ : K ⟶ J) (f : J ⟶ I) :
    RawStep A f → RawStep A (σ ≫ f)
  | .incl a => .incl (A.restr σ f a)
  | .hcomp g hg φ u a₀ hagree =>
      .hcomp (cubeLift σ ≫ g)
        (by rw [← Category.assoc, face1_cubeLift, Category.assoc, hg])
        (Face.subst σ φ)
        (Tube.pull σ u)
        (cast (congrArg A.fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
          (A.restr σ (CubeCat.face0 J ≫ g) a₀))
        (fun {L} τ hτ => by
          have hcast : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : A.fiber f₁),
              HEq (A.restr τ f₂ (cast (congrArg A.fiber hf) x)) (A.restr τ f₁ x) := by
            rintro _ _ rfl _; rfl
          refine eq_of_heq ((hcast _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _).trans ?_)
          refine (heq_of_eq (A.restr_comp τ σ (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
          have hτ' : φ.holds (τ ≫ σ) := by rw [Face.holds_subst_iff] at hτ; exact hτ
          refine (heq_of_eq (hagree (τ ≫ σ) hτ')).trans ?_
          -- Goal: HEq (u.at0.val (τ ≫ σ) hτ') ((Tube.pull σ u).at0.val τ hτ)
          dsimp only [Tube.at0, Tube.pull]
          have haux : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
              (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
              HEq (u.val ρ₁ h₁) (u.val ρ₂ h₂) := by
            rintro _ _ rfl _ _; rfl
          exact haux ((τ ≫ σ) ≫ CubeCat.face0 J) ((τ ≫ CubeCat.face0 K) ≫ cubeLift σ)
            (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _)

private theorem hcomp_heq {I J : CubeCat} {A : HSFam.{0} I} {f₁ f₂ : J ⟶ I} (hf : f₁ = f₂)
    {g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ I} (hg : g₁ = g₂)
    {hg₁ : CubeCat.face1 J ≫ g₁ = f₁} {hg₂ : CubeCat.face1 J ≫ g₂ = f₂}
    {φ₁ φ₂ : Face J.dim} (hφ : φ₁ = φ₂)
    {u₁ : Tube A g₁ φ₁} {u₂ : Tube A g₂ φ₂} (hu : HEq u₁ u₂)
    {a₁ : A.fiber (CubeCat.face0 J ≫ g₁)} {a₂ : A.fiber (CubeCat.face0 J ≫ g₂)} (ha : HEq a₁ a₂)
    {hagree₁ hagree₂} :
    HEq (RawStep.hcomp g₁ hg₁ φ₁ u₁ a₁ hagree₁) (RawStep.hcomp g₂ hg₂ φ₂ u₂ a₂ hagree₂) := by
  subst hf; subst hg; subst hφ
  cases eq_of_heq hu; cases eq_of_heq ha; rfl

theorem restr_id {I J : CubeCat} {A : HSFam.{0} I} (f : J ⟶ I) (x : RawStep A f) :
    restr (𝟙 J) f x = x := by
  cases x with
  | incl a =>
    show RawStep.incl (A.restr (𝟙 J) f a) = RawStep.incl a
    rw [A.restr_id]
  | hcomp g hg φ u a₀ hagree =>
    apply eq_of_heq
    refine hcomp_heq (Category.id_comp f)
      (by rw [cubeLift_id_eq, Category.id_comp])
      (face_subst_id_eq φ) ?_ ?_
    · have htube : ∀ (g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ I) (hg' : g₁ = g₂)
          (φ₁ φ₂ : Face J.dim) (hφ' : φ₁ = φ₂)
          (t₁ : Tube A g₁ φ₁) (t₂ : Tube A g₂ φ₂),
          (∀ {L : CubeCat} (σ : L ⟶ CubeCat.prod J CubeCat.one)
            (h₁ : (Face.subst (CubeCat.wk J) φ₁).holds σ)
            (h₂ : (Face.subst (CubeCat.wk J) φ₂).holds σ),
            HEq (t₁.val σ h₁) (t₂.val σ h₂)) → HEq t₁ t₂ := by
        rintro _ _ rfl _ _ rfl t₁ t₂ h
        exact heq_of_eq (PartialElem.ext (fun σ hσ => eq_of_heq (h σ hσ hσ)))
      refine htube _ _ (by rw [cubeLift_id_eq, Category.id_comp]) _ _ (face_subst_id_eq φ) _ _ ?_
      intro L σ h₁ h₂
      dsimp only [Tube.pull]
      have haux : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
          (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
          (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
          HEq (u.val ρ₁ h₁') (u.val ρ₂ h₂') := by rintro _ _ rfl _ _; rfl
      exact haux (σ ≫ cubeLift (𝟙 J)) σ (by rw [cubeLift_id_eq, Category.comp_id]) _ h₂
    · exact (cast_heq _ _).trans (heq_of_eq (A.restr_id _ a₀))

theorem restr_comp {I L K J : CubeCat} {A : HSFam.{0} I}
    (h : L ⟶ K) (σ : K ⟶ J) (f : J ⟶ I) (x : RawStep A f) :
    restr (h ≫ σ) f x = restr h (σ ≫ f) (restr σ f x) := by
  cases x with
  | incl a =>
    show RawStep.incl (A.restr (h ≫ σ) f a) = RawStep.incl (A.restr h (σ ≫ f) (A.restr σ f a))
    rw [A.restr_comp]
  | hcomp g hg φ u a₀ hagree =>
    apply eq_of_heq
    refine hcomp_heq rfl
      (by rw [← cubeLift_comp_eq, Category.assoc])
      (face_subst_comp_eq h σ φ).symm ?_ ?_
    · have htube : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg' : g₁ = g₂)
          (φ₁ φ₂ : Face L.dim) (hφ' : φ₁ = φ₂)
          (t₁ : Tube A g₁ φ₁) (t₂ : Tube A g₂ φ₂),
          (∀ {M : CubeCat} (τ : M ⟶ CubeCat.prod L CubeCat.one)
            (h₁ : (Face.subst (CubeCat.wk L) φ₁).holds τ)
            (h₂ : (Face.subst (CubeCat.wk L) φ₂).holds τ),
            HEq (t₁.val τ h₁) (t₂.val τ h₂)) → HEq t₁ t₂ := by
        rintro _ _ rfl _ _ rfl t₁ t₂ h'
        exact heq_of_eq (PartialElem.ext (fun τ hτ => eq_of_heq (h' τ hτ hτ)))
      refine htube _ _ (by rw [← cubeLift_comp_eq, Category.assoc]) _ _
        (face_subst_comp_eq h σ φ).symm _ _ ?_
      intro M τ h₁ h₂
      dsimp only [Tube.pull]
      have haux : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
          (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
          (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
          HEq (u.val ρ₁ h₁') (u.val ρ₂ h₂') := by rintro _ _ rfl _ _; rfl
      exact haux (τ ≫ cubeLift (h ≫ σ)) ((τ ≫ cubeLift h) ≫ cubeLift σ)
        (by rw [Category.assoc, cubeLift_comp_eq]) _ _
    · refine (cast_heq _ _).trans ?_
      refine (heq_of_eq (A.restr_comp h σ (CubeCat.face0 J ≫ g) a₀)).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hcast : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : A.fiber f₁),
          HEq (A.restr h f₁ x) (A.restr h f₂ (cast (congrArg A.fiber hf) x)) := by
        rintro _ _ rfl _; rfl
      exact hcast _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _

end RawStep

/-- Quotient relation on `RawStep A f`:
    - `face`: when `φ.holds (𝟙 J)`, `hcomp` reduces to `incl (u.at1 (𝟙 J))`.
    - `extra`: stage-compatibility relation injected from the previous stage. -/
inductive StepRel {I : CubeCat} (A : HSFam.{0} I)
    (extra : ∀ {J : CubeCat} {f : J ⟶ I}, RawStep A f → RawStep A f → Prop)
    {J : CubeCat} {f : J ⟶ I} : RawStep A f → RawStep A f → Prop
  | face (g : CubeCat.prod J CubeCat.one ⟶ I) (hg : CubeCat.face1 J ≫ g = f)
      (φ : Face J.dim) (hφ : φ.holds (𝟙 J)) (u : Tube A g φ)
      (a₀ : A.fiber (CubeCat.face0 J ≫ g))
      (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
      StepRel A extra
        (.hcomp g hg φ u a₀ hagree)
        (.incl (cast (congrArg A.fiber (by rw [Category.id_comp, hg])) (u.at1.val (𝟙 J) hφ)))
  | extra {x y : RawStep A f} (h : extra x y) : StepRel A extra x y

theorem StepRel.restr_compat {I K J : CubeCat} {A : HSFam.{0} I}
    {extra : ∀ {L : CubeCat} {f : L ⟶ I}, RawStep A f → RawStep A f → Prop}
    (hextra : ∀ {M L : CubeCat} (τ : M ⟶ L) {f : L ⟶ I} {x y : RawStep A f},
      extra x y → extra (RawStep.restr τ f x) (RawStep.restr τ f y))
    (σ : K ⟶ J) {f : J ⟶ I} {x y : RawStep A f} (h : StepRel A extra x y) :
    Quot.mk (StepRel A extra) (RawStep.restr σ f x) =
      Quot.mk (StepRel A extra) (RawStep.restr σ f y) := by
  cases h with
  | extra hx => exact Quot.sound (StepRel.extra (hextra σ hx))
  | face g hg φ hφ u a₀ hagree =>
    have hφ' : (Face.subst σ φ).holds (𝟙 K) := by
      rw [Face.holds_subst_iff, Category.id_comp]
      simpa [Category.comp_id] using Face.holds_comp σ hφ
    refine (Quot.sound (StepRel.face (cubeLift σ ≫ g) _ (Face.subst σ φ) hφ'
      (Tube.pull σ u) _ _)).trans ?_
    congr 1
    dsimp only [RawStep.restr]
    congr 1
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have hcast : ∀ (f₁ f₂ : J ⟶ I) (hf : f₁ = f₂) (x : A.fiber f₁),
        HEq (A.restr σ f₁ x) (A.restr σ f₂ (cast (congrArg A.fiber hf) x)) := by
      rintro _ _ rfl _; rfl
    refine (?_ : HEq _ _).trans (hcast _ _ (by rw [Category.id_comp, hg]) _)
    refine (?_ : HEq _ _).trans (heq_of_eq (u.at1.nat σ (𝟙 J) hφ)).symm
    dsimp only [Tube.at1, Tube.pull]
    have haux : ∀ (ρ₁ ρ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
        (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
        (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
        HEq (u.val ρ₁ h₁) (u.val ρ₂ h₂) := by rintro _ _ rfl _ _; rfl
    exact haux ((𝟙 K ≫ CubeCat.face1 K) ≫ cubeLift σ) ((σ ≫ 𝟙 J) ≫ CubeCat.face1 J)
      (by rw [Category.id_comp, Category.comp_id, face1_cubeLift]) _ _

/-- One step of fibrant replacement as an `HSFam.{0} I`. -/
def oneStepHSFam {I : CubeCat} (A : HSFam.{0} I)
    (extra : ∀ {J : CubeCat} {f : J ⟶ I}, RawStep A f → RawStep A f → Prop)
    (hextra : ∀ {K J : CubeCat} (σ : K ⟶ J) {f : J ⟶ I} {x y : RawStep A f},
      extra x y → extra (RawStep.restr σ f x) (RawStep.restr σ f y)) :
    HSFam.{0} I where
  fiber f := Quot (StepRel A extra (f := f))
  restr σ f := Quot.lift (fun x => Quot.mk _ (RawStep.restr σ f x))
    (fun _ _ h => StepRel.restr_compat hextra σ h)
  restr_id f x := by
    induction x using Quot.ind with
    | _ r =>
      change Quot.mk _ (RawStep.restr (𝟙 _) f r) = Quot.mk _ r
      rw [RawStep.restr_id]
  restr_comp h σ f x := by
    induction x using Quot.ind with
    | _ r =>
      change Quot.mk _ (RawStep.restr (h ≫ σ) f r) = Quot.mk _ (RawStep.restr h (σ ≫ f) (RawStep.restr σ f r))
      rw [RawStep.restr_comp]

/-! ## 3. The $\omega$-Chain `fibStage X n` and `fibReplSeq X` -/

/-- Stage data for the fibrant replacement $\omega$-chain: a presheaf family `fam`
    together with the stage-compatibility relation `nextExtra` to enforce at the next step. -/
structure StageData (I : CubeCat) where
  fam : HSFam.{0} I
  nextExtra : ∀ {J : CubeCat} {f : J ⟶ I}, RawStep fam f → RawStep fam f → Prop
  nextExtra_restr : ∀ {K J : CubeCat} (σ : K ⟶ J) {f : J ⟶ I} {x y : RawStep fam f},
    nextExtra x y → nextExtra (RawStep.restr σ f x) (RawStep.restr σ f y)

/-- Stage 0 of the fibrant replacement chain: the input presheaf `X` with no extra relation. -/
def stageZero {I : CubeCat} (X : HSFam.{0} I) : StageData I where
  fam := X
  nextExtra _ _ := False
  nextExtra_restr {_ _} _ {_} {_ _} h := h

/-- Advance a stage by one formal `hcomp` layer, recording `incl (hcomp_n ...) ~ hcomp_{n+1} (step ∘ ...)`
    as `nextExtra` for the subsequent stage. -/
def stageSucc {I : CubeCat} (S : StageData I) : StageData I :=
  let fam' := oneStepHSFam S.fam S.nextExtra S.nextExtra_restr
  let stepFn : ∀ {J : CubeCat} (f : J ⟶ I), S.fam.fiber f → fam'.fiber f :=
    fun _ a => Quot.mk _ (RawStep.incl a)
  let hstepFn : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (a : S.fam.fiber f),
      fam'.restr σ f (stepFn f a) = stepFn (σ ≫ f) (S.fam.restr σ f a) :=
    fun _ _ _ => rfl
  { fam := fam'
    nextExtra := fun {J} {f} x y =>
      ∃ (g : CubeCat.prod J CubeCat.one ⟶ I) (hg : CubeCat.face1 J ≫ g = f)
        (φ : Face J.dim) (u : Tube S.fam g φ) (a₀ : S.fam.fiber (CubeCat.face0 J ≫ g))
        (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
          S.fam.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ),
        x = RawStep.incl (Quot.mk _ (RawStep.hcomp g hg φ u a₀ hagree)) ∧
        y = RawStep.hcomp g hg φ (mapTube stepFn hstepFn u) (stepFn _ a₀)
          (fun {K} σ hσ => by rw [hstepFn, hagree σ hσ]; rfl)
    nextExtra_restr := by
      intro K J σ f x y ⟨g, hg, φ, u, a₀, hagree, hx, hy⟩
      subst hx; subst hy
      refine ⟨cubeLift σ ≫ g,
        by rw [← Category.assoc, face1_cubeLift, Category.assoc, hg],
        Face.subst σ φ,
        Tube.pull σ u,
        cast (congrArg S.fam.fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
          (S.fam.restr σ (CubeCat.face0 J ≫ g) a₀),
        ?_, rfl, ?_⟩
      · intro L τ hτ
        have hcast : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (a : S.fam.fiber f₁),
            HEq (S.fam.restr τ f₂ (cast (congrArg S.fam.fiber hf) a)) (S.fam.restr τ f₁ a) := by
          rintro _ _ rfl _; rfl
        refine eq_of_heq ((hcast _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _).trans ?_)
        refine (heq_of_eq (S.fam.restr_comp τ σ (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
        have hτ' : φ.holds (τ ≫ σ) := by rw [Face.holds_subst_iff] at hτ; exact hτ
        refine (heq_of_eq (hagree (τ ≫ σ) hτ')).trans ?_
        dsimp only [Tube.at0, Tube.pull]
        have haux : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
            (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
            (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
            HEq (u.val ρ₁ h₁) (u.val ρ₂ h₂) := by rintro _ _ rfl _ _; rfl
        exact haux ((τ ≫ σ) ≫ CubeCat.face0 J) ((τ ≫ CubeCat.face0 K) ≫ cubeLift σ)
          (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _
      · dsimp only [RawStep.restr]
        apply eq_of_heq
        refine RawStep.hcomp_heq rfl rfl rfl (heq_of_eq (mapTube_pull stepFn hstepFn σ u)) ?_
        have hcast : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (a : S.fam.fiber f₁),
            HEq (cast (congrArg fam'.fiber hf) (stepFn f₁ a))
              (stepFn f₂ (cast (congrArg S.fam.fiber hf) a)) := by
          rintro _ _ rfl _; rfl
        exact (hcast _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          (S.fam.restr σ (CubeCat.face0 J ≫ g) a₀)) }

/-- Stage `n` of the fibrant replacement chain for `X : HSFam.{0} I`. -/
def fibStage {I : CubeCat} (X : HSFam.{0} I) : ℕ → StageData I
  | 0 => stageZero X
  | n + 1 => stageSucc (fibStage X n)

/-- The sequential diagram `SeqHSFam.{0}` of the fibrant replacement of `X`. -/
def fibReplSeq {I : CubeCat} (X : HSFam.{0} I) : SeqHSFam.{0} (I := I) where
  fam n := (fibStage X n).fam
  step := fun _ {_} _ a => Quot.mk _ (RawStep.incl a)
  step_restr _ _ _ _ _ _ := rfl

/-- Step a tube from stage `n` to stage `n + 1` in `fibReplSeq X`. -/
def fibReplStepTube {I J : CubeCat} (X : HSFam.{0} I) (n : ℕ)
    {g : CubeCat.prod J CubeCat.one ⟶ I} {φ : Face J.dim}
    (u : Tube ((fibReplSeq X).fam n) g φ) :
    Tube ((fibReplSeq X).fam (n + 1)) g φ :=
  mapTube ((fibReplSeq X).step n) (fun σ f a => (fibReplSeq X).step_restr n σ f a) u

/-- Formal `hcomp` constructor at stage `n + 1` of `fibReplSeq X`. -/
def fibStageHcomp {I J : CubeCat} (X : HSFam.{0} I) (n : ℕ)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube ((fibReplSeq X).fam n) g φ)
    (a₀ : ((fibReplSeq X).fam n).fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    ((fibReplSeq X).fam (n + 1)).fiber (CubeCat.face1 J ≫ g) :=
  Quot.mk _ (RawStep.hcomp g rfl φ u a₀ hagree)

/-- Stage-compatibility law: stepping `fibStageHcomp X n` to stage `n + 2` equals
    `fibStageHcomp X (n + 1)` on the stepped open box! -/
theorem step_fibStageHcomp {I J : CubeCat} (X : HSFam.{0} I) (n : ℕ)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube ((fibReplSeq X).fam n) g φ)
    (a₀ : ((fibReplSeq X).fam n).fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    (fibReplSeq X).step (n + 1) (CubeCat.face1 J ≫ g) (fibStageHcomp X n g φ u a₀ hagree) =
      fibStageHcomp X (n + 1) g φ
        (fibReplStepTube X n u)
        ((fibReplSeq X).step n (CubeCat.face0 J ≫ g) a₀)
        (fun {K} σ hσ => by
          rw [(fibReplSeq X).step_restr, hagree σ hσ]; rfl) :=
  Quot.sound (StepRel.extra ⟨g, rfl, φ, u, a₀, hagree, rfl, rfl⟩)

private theorem shiftTo_step_succ {I J : CubeCat} (S : SeqHSFam.{0} (I := I))
    {n k : ℕ} (h : n ≤ k) (g : J ⟶ I) (x : (S.fam n).fiber g) :
    S.shiftTo (Nat.le_succ_of_le h) g x = S.step k g (S.shiftTo h g x) := by
  rw [← S.shiftTo_succ k g, S.shiftTo_trans]

/-- Multi-step shift compatibility: `shiftTo (n + 1 ≤ m + 1) (fibStageHcomp n u a₀) =
    fibStageHcomp m (shiftPartial (n ≤ m) u) (shiftTo (n ≤ m) a₀)`. -/
theorem shiftTo_fibStageHcomp {I J : CubeCat} (X : HSFam.{0} I) {n m : ℕ} (h : n ≤ m)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube ((fibReplSeq X).fam n) g φ)
    (a₀ : ((fibReplSeq X).fam n).fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    (fibReplSeq X).shiftTo (Nat.succ_le_succ h) (CubeCat.face1 J ≫ g)
        (fibStageHcomp X n g φ u a₀ hagree) =
      fibStageHcomp X m g φ
        ((fibReplSeq X).shiftPartial h u)
        ((fibReplSeq X).shiftTo h (CubeCat.face0 J ≫ g) a₀)
        (fun {K} σ hσ => by
          rw [(fibReplSeq X).shiftTo_restr, hagree σ hσ]; rfl) := by
  induction h with
  | refl =>
    have hu : (fibReplSeq X).shiftPartial (Nat.le_refl n) u = u := by
      ext K σ hσ; exact (fibReplSeq X).shiftTo_refl n _ _
    have ha : (fibReplSeq X).shiftTo (Nat.le_refl n) (CubeCat.face0 J ≫ g) a₀ = a₀ :=
      (fibReplSeq X).shiftTo_refl n _ _
    rw [(fibReplSeq X).shiftTo_refl (n + 1)]
    exact congrArg (Quot.mk _)
      (eq_of_heq (RawStep.hcomp_heq rfl rfl rfl (heq_of_eq hu.symm) (heq_of_eq ha.symm)))
  | @step k hnk ih =>
    rw [shiftTo_step_succ (fibReplSeq X) (Nat.succ_le_succ hnk), ih, step_fibStageHcomp]
    have hu : fibReplStepTube X k ((fibReplSeq X).shiftPartial hnk u) =
        (fibReplSeq X).shiftPartial (Nat.le_succ_of_le hnk) u := by
      ext K σ hσ; exact (shiftTo_step_succ (fibReplSeq X) hnk _ _).symm
    have ha : (fibReplSeq X).step k (CubeCat.face0 J ≫ g)
          ((fibReplSeq X).shiftTo hnk (CubeCat.face0 J ≫ g) a₀) =
        (fibReplSeq X).shiftTo (Nat.le_succ_of_le hnk) (CubeCat.face0 J ≫ g) a₀ :=
      (shiftTo_step_succ (fibReplSeq X) hnk _ _).symm
    exact congrArg (Quot.mk _)
      (eq_of_heq (RawStep.hcomp_heq rfl rfl rfl (heq_of_eq hu) (heq_of_eq ha)))

/-- Stage-independence in the colimit: two lifted open boxes representing the same open box
    in `(fibReplSeq X).colim` produce the EXACT SAME `hcomp` element in `(fibReplSeq X).colim`! -/
theorem incl_fibStageHcomp_eq {I J : CubeCat} (X : HSFam.{0} I)
    {g : CubeCat.prod J CubeCat.one ⟶ I} {φ : Face J.dim}
    {n₁ n₂ : ℕ}
    {u₁ : Tube ((fibReplSeq X).fam n₁) g φ} {u₂ : Tube ((fibReplSeq X).fam n₂) g φ}
    {a₁ : ((fibReplSeq X).fam n₁).fiber (CubeCat.face0 J ≫ g)}
    {a₂ : ((fibReplSeq X).fam n₂).fiber (CubeCat.face0 J ≫ g)}
    (hagree₁ : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n₁).restr σ (CubeCat.face0 J ≫ g) a₁ = u₁.at0.val σ hσ)
    (hagree₂ : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n₂).restr σ (CubeCat.face0 J ≫ g) a₂ = u₂.at0.val σ hσ)
    (hu : (fibReplSeq X).inclPartial n₁ u₁ = (fibReplSeq X).inclPartial n₂ u₂)
    (ha : (fibReplSeq X).incl n₁ (CubeCat.face0 J ≫ g) a₁ =
      (fibReplSeq X).incl n₂ (CubeCat.face0 J ≫ g) a₂) :
    (fibReplSeq X).incl (n₁ + 1) (CubeCat.face1 J ≫ g) (fibStageHcomp X n₁ g φ u₁ a₁ hagree₁) =
      (fibReplSeq X).incl (n₂ + 1) (CubeCat.face1 J ≫ g) (fibStageHcomp X n₂ g φ u₂ a₂ hagree₂) := by
  -- Find a common stage `M ≥ max n₁ n₂` where both tubes and bases become strictly equal!
  let M₀ := max n₁ n₂
  have h1 : n₁ ≤ M₀ := Nat.le_max_left _ _
  have h2 : n₂ ≤ M₀ := Nat.le_max_right _ _
  let u₁' := (fibReplSeq X).shiftPartial h1 u₁
  let u₂' := (fibReplSeq X).shiftPartial h2 u₂
  let a₁' := (fibReplSeq X).shiftTo h1 (CubeCat.face0 J ≫ g) a₁
  let a₂' := (fibReplSeq X).shiftTo h2 (CubeCat.face0 J ≫ g) a₂
  have ha' : (fibReplSeq X).incl M₀ (CubeCat.face0 J ≫ g) a₁' =
      (fibReplSeq X).incl M₀ (CubeCat.face0 J ≫ g) a₂' := by
    rw [(fibReplSeq X).incl_shiftTo, (fibReplSeq X).incl_shiftTo, ha]
  obtain ⟨ka, hM₀ka, _, hka⟩ := Quotient.exact ha'
  have hface : ∀ (ρ : Fin (CubeCat.prod J CubeCat.one).dim → K3)
      (_ : (Face.subst (CubeCat.wk J) φ).1 ρ = true),
      ∃ k, ∃ (hk : M₀ ≤ k),
        (fibReplSeq X).shiftTo hk (faceIncl ρ ≫ g)
            (u₁'.val (faceIncl ρ) ((holds_faceIncl_iff _ ρ).mpr ‹_›)) =
          (fibReplSeq X).shiftTo hk (faceIncl ρ ≫ g)
            (u₂'.val (faceIncl ρ) ((holds_faceIncl_iff _ ρ).mpr ‹_›)) := by
    intro ρ hρ
    have heq : (fibReplSeq X).incl M₀ (faceIncl ρ ≫ g)
          (u₁'.val (faceIncl ρ) ((holds_faceIncl_iff _ ρ).mpr hρ)) =
        (fibReplSeq X).incl M₀ (faceIncl ρ ≫ g)
          (u₂'.val (faceIncl ρ) ((holds_faceIncl_iff _ ρ).mpr hρ)) := by
      have h1' : (fibReplSeq X).inclPartial M₀ u₁' = (fibReplSeq X).inclPartial M₀ u₂' := by
        rw [(fibReplSeq X).inclPartial_shiftPartial, (fibReplSeq X).inclPartial_shiftPartial, hu]
      exact congrArg (fun t : PartialElem _ _ _ => t.val (faceIncl ρ) ((holds_faceIncl_iff _ ρ).mpr hρ)) h1'
    obtain ⟨k, hk, _, hkeq⟩ := Quotient.exact heq
    exact ⟨k, hk, hkeq⟩
  let faceStage : (Fin (CubeCat.prod J CubeCat.one).dim → K3) → ℕ :=
    fun ρ => if hρ : (Face.subst (CubeCat.wk J) φ).1 ρ = true then (hface ρ hρ).choose else M₀
  let M := max ka (listMax (allK3Vec (CubeCat.prod J CubeCat.one).dim) faceStage)
  have hkaM : ka ≤ M := Nat.le_max_left _ _
  have hM₀M : M₀ ≤ M := Nat.le_trans hM₀ka hkaM
  have h1M : n₁ ≤ M := Nat.le_trans h1 hM₀M
  have h2M : n₂ ≤ M := Nat.le_trans h2 hM₀M
  have haM : (fibReplSeq X).shiftTo h1M (CubeCat.face0 J ≫ g) a₁ =
      (fibReplSeq X).shiftTo h2M (CubeCat.face0 J ≫ g) a₂ := by
    have hstep := congrArg ((fibReplSeq X).shiftTo hkaM (CubeCat.face0 J ≫ g)) hka
    rw [(fibReplSeq X).shiftTo_trans, (fibReplSeq X).shiftTo_trans] at hstep
    simpa [a₁', a₂', (fibReplSeq X).shiftTo_trans] using hstep
  have huM : (fibReplSeq X).shiftPartial h1M u₁ = (fibReplSeq X).shiftPartial h2M u₂ := by
    ext K σ hσ
    have hρ : (Face.subst (CubeCat.wk J) φ).1 (evalMid σ) = true :=
      (holds_iff_evalMid _ σ).mp hσ
    have hle_fs : faceStage (evalMid σ) ≤ M :=
      Nat.le_trans (le_listMax faceStage (mem_allK3Vec (evalMid σ))) (Nat.le_max_right _ _)
    have hkM : (hface (evalMid σ) hρ).choose ≤ M := by
      simpa [faceStage, hρ] using hle_fs
    have hspec := (hface (evalMid σ) hρ).choose_spec
    have heq_ρ := congrArg ((fibReplSeq X).shiftTo hkM (faceIncl (evalMid σ) ≫ g)) hspec.choose_spec
    rw [(fibReplSeq X).shiftTo_trans, (fibReplSeq X).shiftTo_trans] at heq_ρ
    have hrestr := congrArg (((fibReplSeq X).fam M).restr σ (faceIncl (evalMid σ) ≫ g)) heq_ρ
    rw [(fibReplSeq X).shiftTo_restr, (fibReplSeq X).shiftTo_restr, u₁'.nat, u₂'.nat] at hrestr
    have haux : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (_ : τ₁ = τ₂)
        (hτ₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁)
        (hτ₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
        (fibReplSeq X).shiftTo hM₀M (τ₁ ≫ g) (u₁'.val τ₁ hτ₁) =
          (fibReplSeq X).shiftTo hM₀M (τ₁ ≫ g) (u₂'.val τ₁ hτ₁) →
        (fibReplSeq X).shiftTo hM₀M (τ₂ ≫ g) (u₁'.val τ₂ hτ₂) =
          (fibReplSeq X).shiftTo hM₀M (τ₂ ≫ g) (u₂'.val τ₂ hτ₂) := by
      rintro _ _ rfl _ _ hx; exact hx
    have heq_σ := haux (σ ≫ faceIncl (evalMid σ)) σ (comp_faceIncl_evalMid σ) _ hσ hrestr
    simpa [u₁', u₂', SeqHSFam.shiftPartial, (fibReplSeq X).shiftTo_trans] using heq_σ
  -- Now shift both `fibStageHcomp` elements to `M + 1`!
  rw [← (fibReplSeq X).incl_shiftTo (Nat.succ_le_succ h1M),
      ← (fibReplSeq X).incl_shiftTo (Nat.succ_le_succ h2M),
      shiftTo_fibStageHcomp X h1M, shiftTo_fibStageHcomp X h2M]
  congr 1
  exact congrArg (Quot.mk _)
    (eq_of_heq (RawStep.hcomp_heq rfl rfl rfl (heq_of_eq huM) (heq_of_eq haM)))

/-! ## 4. `fibReplFam X : FibFam.{0} I` and Canonical Map `fibReplEta X` -/

/-- Kan composition operation on `(fibReplSeq X).colim`. -/
def fibReplCompOp {I J : CubeCat} (X : HSFam.{0} I)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube (fibReplSeq X).colim g φ)
    (a₀ : (fibReplSeq X).colim.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      (fibReplSeq X).colim.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    (fibReplSeq X).colim.fiber (CubeCat.face1 J ≫ g) :=
  let h := (fibReplSeq X).liftOpenBox g φ u a₀ hagree
  let N := h.choose
  let uN := h.choose_spec.choose
  let aN := h.choose_spec.choose_spec.choose
  (fibReplSeq X).incl (N + 1) (CubeCat.face1 J ≫ g)
    (fibStageHcomp X N g φ uN aN (fun {_} => h.choose_spec.choose_spec.choose_spec.2.2))

/-- The Kan composition structure on `(fibReplSeq X).colim`. -/
def fibReplComp {I : CubeCat} (X : HSFam.{0} I) : CompStruct (fibReplSeq X).colim where
  comp {J} g φ u a₀ hagree := fibReplCompOp X g φ u a₀ hagree
  comp_face {J} g φ u a₀ hagree {K} σ hσ := by
    dsimp only [fibReplCompOp]
    let h := (fibReplSeq X).liftOpenBox g φ u a₀ hagree
    let N := h.choose
    let uN := h.choose_spec.choose
    let aN := h.choose_spec.choose_spec.choose
    let huN := h.choose_spec.choose_spec.choose_spec.1
    let hagreeN : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : φ.holds τ),
        ((fibReplSeq X).fam N).restr τ (CubeCat.face0 J ≫ g) aN = uN.at0.val τ hτ :=
      fun {L} => h.choose_spec.choose_spec.choose_spec.2.2
    show (fibReplSeq X).colim.restr σ (CubeCat.face1 J ≫ g)
        ((fibReplSeq X).incl (N + 1) (CubeCat.face1 J ≫ g) (fibStageHcomp X N g φ uN aN hagreeN)) =
      u.at1.val σ hσ
    rw [(fibReplSeq X).incl_restr]
    have hφ' : (Face.subst σ φ).holds (𝟙 K) := by
      rw [Face.holds_subst_iff, Category.id_comp]; exact hσ
    have hface : ((fibReplSeq X).fam (N + 1)).restr σ (CubeCat.face1 J ≫ g)
          (fibStageHcomp X N g φ uN aN hagreeN) =
        (fibReplSeq X).step N (σ ≫ CubeCat.face1 J ≫ g) (uN.at1.val σ hσ) := by
      change Quot.mk _ (RawStep.restr σ (CubeCat.face1 J ≫ g) (RawStep.hcomp g rfl φ uN aN hagreeN)) =
        Quot.mk _ (RawStep.incl (uN.at1.val σ hσ))
      refine (Quot.sound (StepRel.face (cubeLift σ ≫ g) _ (Face.subst σ φ) hφ'
        (Tube.pull σ uN) _ _)).trans ?_
      congr 1; congr 1
      apply eq_of_heq
      refine (cast_heq _ _).trans ?_
      dsimp only [Tube.at1, Tube.pull]
      have haux : ∀ (ρ₁ ρ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
          (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
          (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
          HEq (uN.val ρ₁ h₁) (uN.val ρ₂ h₂) := by rintro _ _ rfl _ _; rfl
      exact haux ((𝟙 K ≫ CubeCat.face1 K) ≫ cubeLift σ) (σ ≫ CubeCat.face1 J)
        (by rw [Category.id_comp, face1_cubeLift]) _ _
    rw [hface, (fibReplSeq X).incl_step]
    exact congrArg (fun t : PartialElem _ _ _ => t.val (σ ≫ CubeCat.face1 J)
      (by rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ)) huN
  comp_natural {K J} f g φ u a₀ hagree := by
    dsimp only [fibReplCompOp]
    let h₁ := (fibReplSeq X).liftOpenBox g φ u a₀ hagree
    let N₁ := h₁.choose
    let u₁ := h₁.choose_spec.choose
    let a₁ := h₁.choose_spec.choose_spec.choose
    let hu₁ := h₁.choose_spec.choose_spec.choose_spec.1
    let ha₁ := h₁.choose_spec.choose_spec.choose_spec.2.1
    let hagree₁ : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : φ.holds τ),
        ((fibReplSeq X).fam N₁).restr τ (CubeCat.face0 J ≫ g) a₁ = u₁.at0.val τ hτ :=
      fun {L} => h₁.choose_spec.choose_spec.choose_spec.2.2
    let h₂ := (fibReplSeq X).liftOpenBox (cubeLift f ≫ g) (Face.subst f φ) (Tube.pull f u)
      (cast (congrArg (fibReplSeq X).colim.fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
        ((fibReplSeq X).colim.restr f (CubeCat.face0 J ≫ g) a₀))
      (by
        intro L σ hσ
        have hcast : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : (fibReplSeq X).colim.fiber f₁),
            HEq ((fibReplSeq X).colim.restr σ f₂ (cast (congrArg (fibReplSeq X).colim.fiber hf) x))
              ((fibReplSeq X).colim.restr σ f₁ x) := by rintro _ _ rfl _; rfl
        refine eq_of_heq ((hcast _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _).trans ?_)
        refine (heq_of_eq ((fibReplSeq X).colim.restr_comp σ f (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
        have hσ' : φ.holds (σ ≫ f) := by rw [Face.holds_subst_iff] at hσ; exact hσ
        refine (heq_of_eq (hagree (σ ≫ f) hσ')).trans ?_
        dsimp only [Tube.at0, Tube.pull]
        have haux : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
            (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
            (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
            HEq (u.val ρ₁ h₁') (u.val ρ₂ h₂') := by rintro _ _ rfl _ _; rfl
        exact haux ((σ ≫ f) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 K) ≫ cubeLift f)
          (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _)
    let N₂ := h₂.choose
    let u₂ := h₂.choose_spec.choose
    let a₂ := h₂.choose_spec.choose_spec.choose
    let hu₂ := h₂.choose_spec.choose_spec.choose_spec.1
    let ha₂ := h₂.choose_spec.choose_spec.choose_spec.2.1
    let hagree₂ : ∀ {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst f φ).holds τ),
        ((fibReplSeq X).fam N₂).restr τ (CubeCat.face0 K ≫ cubeLift f ≫ g) a₂ = u₂.at0.val τ hτ :=
      fun {L} => h₂.choose_spec.choose_spec.choose_spec.2.2
    show HEq ((fibReplSeq X).colim.restr f (CubeCat.face1 J ≫ g)
        ((fibReplSeq X).incl (N₁ + 1) (CubeCat.face1 J ≫ g) (fibStageHcomp X N₁ g φ u₁ a₁ hagree₁)))
      ((fibReplSeq X).incl (N₂ + 1) (CubeCat.face1 K ≫ cubeLift f ≫ g)
        (fibStageHcomp X N₂ (cubeLift f ≫ g) (Face.subst f φ) u₂ a₂ hagree₂))
    rw [(fibReplSeq X).incl_restr]
    -- Compare the pulled-back stage-`N₁` open box with the stage-`N₂` open box via `incl_fibStageHcomp_eq`!
    let a₁_pull : ((fibReplSeq X).fam N₁).fiber (CubeCat.face0 K ≫ cubeLift f ≫ g) :=
      cast (congrArg ((fibReplSeq X).fam N₁).fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
        (((fibReplSeq X).fam N₁).restr f (CubeCat.face0 J ≫ g) a₁)
    have hagree₁_pull : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
        ((fibReplSeq X).fam N₁).restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) a₁_pull =
          (Tube.pull f u₁).at0.val σ hσ := by
      intro L σ hσ
      have hcast : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : ((fibReplSeq X).fam N₁).fiber f₁),
          HEq (((fibReplSeq X).fam N₁).restr σ f₂ (cast (congrArg ((fibReplSeq X).fam N₁).fiber hf) x))
            (((fibReplSeq X).fam N₁).restr σ f₁ x) := by rintro _ _ rfl _; rfl
      refine eq_of_heq ((hcast _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _).trans ?_)
      refine (heq_of_eq (((fibReplSeq X).fam N₁).restr_comp σ f (CubeCat.face0 J ≫ g) a₁).symm).trans ?_
      have hσ' : φ.holds (σ ≫ f) := by rw [Face.holds_subst_iff] at hσ; exact hσ
      refine (heq_of_eq (hagree₁ (σ ≫ f) hσ')).trans ?_
      dsimp only [Tube.at0, Tube.pull]
      have haux : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
          (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
          (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
          HEq (u₁.val ρ₁ h₁') (u₁.val ρ₂ h₂') := by rintro _ _ rfl _ _; rfl
      exact haux ((σ ≫ f) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 K) ≫ cubeLift f)
        (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _
    have hstage_eq : (fibReplSeq X).incl (N₁ + 1) (CubeCat.face1 K ≫ cubeLift f ≫ g)
          (fibStageHcomp X N₁ (cubeLift f ≫ g) (Face.subst f φ) (Tube.pull f u₁) a₁_pull hagree₁_pull) =
        (fibReplSeq X).incl (N₂ + 1) (CubeCat.face1 K ≫ cubeLift f ≫ g)
          (fibStageHcomp X N₂ (cubeLift f ≫ g) (Face.subst f φ) u₂ a₂ hagree₂) := by
      refine incl_fibStageHcomp_eq X hagree₁_pull hagree₂ ?_ ?_
      · rw [hu₂]
        ext L σ hσ
        change (fibReplSeq X).incl N₁ _ (u₁.val (σ ≫ cubeLift f) _) = u.val (σ ≫ cubeLift f) _
        exact congrArg (fun t : PartialElem _ _ _ => t.val (σ ≫ cubeLift f)
          (by rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
              rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ)) hu₁
      · rw [ha₂]
        dsimp only [a₁_pull]
        have hcast : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : ((fibReplSeq X).fam N₁).fiber f₁),
            (fibReplSeq X).incl N₁ f₂ (cast (congrArg ((fibReplSeq X).fam N₁).fiber hf) x) =
              cast (congrArg (fibReplSeq X).colim.fiber hf) ((fibReplSeq X).incl N₁ f₁ x) := by
          rintro _ _ rfl _; rfl
        rw [hcast _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]),
          ← (fibReplSeq X).incl_restr, ha₁]
    rw [← hstage_eq]
    have hincl_heq : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂)
        (x : ((fibReplSeq X).fam (N₁ + 1)).fiber f₁) (y : ((fibReplSeq X).fam (N₁ + 1)).fiber f₂),
        HEq x y → HEq ((fibReplSeq X).incl (N₁ + 1) f₁ x) ((fibReplSeq X).incl (N₁ + 1) f₂ y) := by
      rintro _ _ rfl _ _ hxy; cases eq_of_heq hxy; rfl
    refine hincl_heq _ _ (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc]) _ _ ?_
    have hquot : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂)
        (r₁ : RawStep ((fibReplSeq X).fam N₁) f₁) (r₂ : RawStep ((fibReplSeq X).fam N₁) f₂),
        HEq r₁ r₂ →
        HEq (Quot.mk (StepRel ((fibReplSeq X).fam N₁) (fibStage X N₁).nextExtra) r₁)
          (Quot.mk (StepRel ((fibReplSeq X).fam N₁) (fibStage X N₁).nextExtra) r₂) := by
      rintro _ _ rfl _ _ hr; cases eq_of_heq hr; rfl
    exact hquot _ _ (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc]) _ _
      (RawStep.hcomp_heq (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc]) rfl rfl HEq.rfl HEq.rfl)

/-- Key reduction: `fibReplComp` on a stage-`n` open box equals `incl (n + 1) (fibStageHcomp n ...)`! -/
theorem fibReplComp_incl {I J : CubeCat} (X : HSFam.{0} I) (n : ℕ)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube ((fibReplSeq X).fam n) g φ)
    (a₀ : ((fibReplSeq X).fam n).fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    (fibReplComp X).comp g φ ((fibReplSeq X).inclPartial n u)
        ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
        (fun {K} σ hσ => by rw [(fibReplSeq X).incl_restr, hagree σ hσ]; rfl) =
      (fibReplSeq X).incl (n + 1) (CubeCat.face1 J ≫ g) (fibStageHcomp X n g φ u a₀ hagree) := by
  dsimp only [fibReplComp]
  let h := (fibReplSeq X).liftOpenBox g φ ((fibReplSeq X).inclPartial n u)
    ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
    (fun {K} σ hσ => by rw [(fibReplSeq X).incl_restr, hagree σ hσ]; rfl)
  exact incl_fibStageHcomp_eq X h.choose_spec.choose_spec.choose_spec.2.2 hagree
    h.choose_spec.choose_spec.choose_spec.1 h.choose_spec.choose_spec.choose_spec.2.1

/-- The universal Kan-fibrant replacement `fibReplFam X : FibFam.{0} I` of `X : HSFam.{0} I`. -/
def fibReplFam {I : CubeCat} (X : HSFam.{0} I) : FibFam.{0} I where
  fam := (fibReplSeq X).colim
  comp := fibReplComp X

/-- Canonical natural map `X → (fibReplFam X).fam` (inclusion of stage 0 into the colimit). -/
def fibReplEta {I : CubeCat} (X : HSFam.{0} I) {J : CubeCat} (f : J ⟶ I) (x : X.fiber f) :
    (fibReplFam X).fam.fiber f :=
  (fibReplSeq X).incl 0 f x

theorem fibReplEta_restr {I K J : CubeCat} (X : HSFam.{0} I)
    (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f) :
    (fibReplFam X).fam.restr σ f (fibReplEta X f x) = fibReplEta X (σ ≫ f) (X.restr σ f x) :=
  ((fibReplSeq X).incl_restr 0 σ f x).symm

/-! ## 5. Non-Dependent Eliminator `fibReplRec` (Universe-Polymorphic `u`) -/

/-- Stage-`n` recursion bundle into any `Y : FibFam.{u} I`. -/
structure RecStage {I : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I) (n : ℕ) where
  fn : ∀ {J : CubeCat} (f : J ⟶ I), ((fibReplSeq X).fam n).fiber f → Y.fam.fiber f
  nat : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
    Y.fam.restr σ f (fn f a) = fn (σ ≫ f) (((fibReplSeq X).fam n).restr σ f a)
  compat_hcomp : ∀ {J : CubeCat} {f : J ⟶ I} (x y : RawStep ((fibReplSeq X).fam n) f),
    (fibStage X n).nextExtra x y →
    (match x with
      | .incl a => fn f a
      | .hcomp g hg φ u a₀ hagree =>
          cast (congrArg Y.fam.fiber hg)
            (Y.comp.comp g φ (mapTube fn nat u) (fn _ a₀)
              (fun {K} σ hσ => by rw [nat, hagree σ hσ]; rfl))) =
    (match y with
      | .incl a => fn f a
      | .hcomp g hg φ u a₀ hagree =>
          cast (congrArg Y.fam.fiber hg)
            (Y.comp.comp g φ (mapTube fn nat u) (fn _ a₀)
              (fun {K} σ hσ => by rw [nat, hagree σ hσ]; rfl)))

def recStageZero {I : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I)
    (η : ∀ {J : CubeCat} (f : J ⟶ I), X.fiber f → Y.fam.fiber f)
    (hη : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ f x)) :
    RecStage X Y 0 where
  fn := η
  nat := hη
  compat_hcomp _ _ h := False.elim h

def recStageSucc {I : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I) (n : ℕ)
    (R : RecStage X Y n) : RecStage X Y (n + 1) :=
  let evalRaw : ∀ {J : CubeCat} (f : J ⟶ I), RawStep ((fibReplSeq X).fam n) f → Y.fam.fiber f :=
    fun f r => match r with
      | .incl a => R.fn f a
      | .hcomp g hg φ u a₀ hagree =>
          cast (congrArg Y.fam.fiber hg)
            (Y.comp.comp g φ (mapTube R.fn R.nat u) (R.fn _ a₀)
              (fun {K} σ hσ => by rw [R.nat]; erw [hagree σ hσ]; rfl))
  let fn' : ∀ {J : CubeCat} (f : J ⟶ I), ((fibReplSeq X).fam (n + 1)).fiber f → Y.fam.fiber f :=
    fun {J} f => Quot.lift (evalRaw f) (fun x y h => by
      cases h with
      | extra hx => exact R.compat_hcomp x y hx
      | face g hg φ hφ u a₀ hagree =>
        dsimp only [evalRaw]
        have hcomp_face := Y.comp.comp_face g φ (mapTube R.fn R.nat u) (R.fn _ a₀)
          (fun {K} σ hσ => by rw [R.nat]; erw [hagree σ hσ]; rfl) (𝟙 _) hφ
        rw [Y.fam.restr_id] at hcomp_face
        apply eq_of_heq
        refine (cast_heq _ _).trans ((heq_of_eq hcomp_face).trans ?_)
        have hcast : ∀ (f₁ f₂ : J ⟶ I) (hf : f₁ = f₂) (a : ((fibReplSeq X).fam n).fiber f₁),
            HEq (R.fn f₁ a) (R.fn f₂ (cast (congrArg ((fibReplSeq X).fam n).fiber hf) a)) := by
          rintro _ _ rfl _; rfl
        exact hcast _ _ (by rw [Category.id_comp, hg]) _)
  let nat' : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (a : ((fibReplSeq X).fam (n + 1)).fiber f),
      Y.fam.restr σ f (fn' f a) = fn' (σ ≫ f) (((fibReplSeq X).fam (n + 1)).restr σ f a) := by
    intro K J σ f a
    induction a using Quot.ind with
    | _ r =>
    cases r with
    | incl x => exact R.nat σ f x
    | hcomp g hg φ u a₀ hagree =>
      change Y.fam.restr σ f (cast (congrArg Y.fam.fiber hg)
          (Y.comp.comp g φ (mapTube R.fn R.nat u) (R.fn _ a₀) _)) =
        cast (congrArg Y.fam.fiber (by rw [← Category.assoc, face1_cubeLift, Category.assoc, hg]))
          (Y.comp.comp (cubeLift σ ≫ g) (Face.subst σ φ)
            (mapTube R.fn R.nat (Tube.pull σ u)) (R.fn _ _) _)
      apply eq_of_heq
      have hcast1 : ∀ (f₁ f₂ : J ⟶ I) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
          HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) y)) (Y.fam.restr σ f₁ y) := by
        rintro _ _ rfl _; rfl
      refine (hcast1 _ _ hg _).trans ?_
      refine (Y.comp.comp_natural σ g φ (mapTube R.fn R.nat u) (R.fn _ a₀) _).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hcomp_cong : ∀ (t₁ t₂ : Tube Y.fam (cubeLift σ ≫ g) (Face.subst σ φ)) (_ : t₁ = t₂)
          (b₁ b₂ : Y.fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g)) (_ : b₁ = b₂) h₁ h₂,
          Y.comp.comp (cubeLift σ ≫ g) (Face.subst σ φ) t₁ b₁ h₁ =
            Y.comp.comp (cubeLift σ ≫ g) (Face.subst σ φ) t₂ b₂ h₂ := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      refine heq_of_eq (hcomp_cong _ _ (mapTube_pull R.fn R.nat σ u) _ _ ?_ _ _)
      apply eq_of_heq
      refine (cast_heq _ _).trans ?_
      rw [R.nat]
      have hcast2 : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : ((fibReplSeq X).fam n).fiber f₁),
          HEq (R.fn f₁ x) (R.fn f₂ (cast (congrArg ((fibReplSeq X).fam n).fiber hf) x)) := by
        rintro _ _ rfl _; rfl
      exact hcast2 _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _
  { fn := fn'
    nat := nat'
    compat_hcomp := by
      intro J f x y ⟨g, hg, φ, u, a₀, hagree, hx, hy⟩
      subst hx; subst hy
      dsimp only
      congr 1 }

def recStage {I : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I)
    (η : ∀ {J : CubeCat} (f : J ⟶ I), X.fiber f → Y.fam.fiber f)
    (hη : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ f x)) :
    (n : ℕ) → RecStage X Y n
  | 0 => recStageZero X Y η hη
  | n + 1 => recStageSucc X Y n (recStage X Y η hη n)

theorem recStage_shiftTo {I J : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I)
    (η : ∀ {K : CubeCat} (f : K ⟶ I), X.fiber f → Y.fam.fiber f)
    (hη : ∀ {L K : CubeCat} (σ : L ⟶ K) (f : K ⟶ I) (x : X.fiber f),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ f x))
    {n m : ℕ} (h : n ≤ m) (f : J ⟶ I) (a : ((fibReplSeq X).fam n).fiber f) :
    (recStage X Y η hη m).fn f ((fibReplSeq X).shiftTo h f a) = (recStage X Y η hη n).fn f a := by
  induction h with
  | refl => rw [(fibReplSeq X).shiftTo_refl n]
  | @step k hnk ih =>
    rw [shiftTo_step_succ (fibReplSeq X) hnk]
    exact ih

/-- Universal non-dependent eliminator `fibReplFam X → Y` into ANY fibrant family `Y : FibFam.{u} I`
    at any universe level `u` (including `fibU` at `u = 1`). -/
def fibReplRec {I : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I)
    (η : ∀ {J : CubeCat} (f : J ⟶ I), X.fiber f → Y.fam.fiber f)
    (hη : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ f x))
    {J : CubeCat} (f : J ⟶ I) :
    (fibReplFam X).fam.fiber f → Y.fam.fiber f :=
  Quot.lift (fun p => (recStage X Y η hη p.1).fn f p.2) (by
    rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨k, h₁, h₂, heq⟩
    rw [← recStage_shiftTo X Y η hη h₁ f x₁, heq, recStage_shiftTo X Y η hη h₂ f x₂])

/-- Strict β-rule: `fibReplRec` on `fibReplEta` computes strictly to `η`! -/
theorem fibReplRec_eta {I : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I)
    (η : ∀ {J : CubeCat} (f : J ⟶ I), X.fiber f → Y.fam.fiber f)
    (hη : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ f x))
    {J : CubeCat} (f : J ⟶ I) (x : X.fiber f) :
    fibReplRec X Y η hη f (fibReplEta X f x) = η f x :=
  rfl

/-- Naturality of `fibReplRec`. -/
theorem fibReplRec_restr {I K J : CubeCat} (X : HSFam.{0} I) (Y : FibFam.{u} I)
    (η : ∀ {L : CubeCat} (f : L ⟶ I), X.fiber f → Y.fam.fiber f)
    (hη : ∀ {M L : CubeCat} (σ : M ⟶ L) (f : L ⟶ I) (x : X.fiber f),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ f x))
    (σ : K ⟶ J) (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f) :
    Y.fam.restr σ f (fibReplRec X Y η hη f a) =
      fibReplRec X Y η hη (σ ≫ f) ((fibReplFam X).fam.restr σ f a) := by
  induction a using Quot.ind with
  | _ p =>
  rcases p with ⟨n, x⟩
  exact (recStage X Y η hη n).nat σ f x

/-- Functoriality of `fibReplRec` under any `CompStruct`-preserving map `m : Y₁ → Y₂`. -/
theorem fibReplRec_map {I : CubeCat} (X : HSFam.{0} I) (Y₁ Y₂ : FibFam.{u} I)
    (η₁ : ∀ {J : CubeCat} (f : J ⟶ I), X.fiber f → Y₁.fam.fiber f)
    (hη₁ : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      Y₁.fam.restr σ f (η₁ f x) = η₁ (σ ≫ f) (X.restr σ f x))
    (η₂ : ∀ {J : CubeCat} (f : J ⟶ I), X.fiber f → Y₂.fam.fiber f)
    (hη₂ : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      Y₂.fam.restr σ f (η₂ f x) = η₂ (σ ≫ f) (X.restr σ f x))
    (m : ∀ {J : CubeCat} (f : J ⟶ I), Y₁.fam.fiber f → Y₂.fam.fiber f)
    (hm_eta : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f), m f (η₁ f x) = η₂ f x)
    (hm_comp : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
      (u₁ : Tube Y₁.fam g φ) (b₁ : Y₁.fam.fiber (CubeCat.face0 J ≫ g)) (h₁)
      (u₂ : Tube Y₂.fam g φ) (b₂ : Y₂.fam.fiber (CubeCat.face0 J ≫ g)) (h₂),
      (∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one) (hσ), m (σ ≫ g) (u₁.val σ hσ) = u₂.val σ hσ) →
      m (CubeCat.face0 J ≫ g) b₁ = b₂ →
      m (CubeCat.face1 J ≫ g) (Y₁.comp.comp g φ u₁ b₁ h₁) = Y₂.comp.comp g φ u₂ b₂ h₂)
    {J : CubeCat} (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f) :
    m f (fibReplRec X Y₁ η₁ hη₁ f a) = fibReplRec X Y₂ η₂ hη₂ f a := by
  have hstage : ∀ (n : ℕ) {L : CubeCat} (g : L ⟶ I) (x : ((fibReplSeq X).fam n).fiber g),
      m g ((recStage X Y₁ η₁ hη₁ n).fn g x) = (recStage X Y₂ η₂ hη₂ n).fn g x := by
    intro n
    induction n with
    | zero => intro L g x; exact hm_eta g x
    | succ n ih =>
      intro L g x
      induction x using Quot.ind with
      | _ r =>
        cases r with
        | incl x => exact ih g x
        | hcomp g₀ hg φ u a₀ hagree =>
          dsimp only [recStage, recStageSucc]
          have hcast : ∀ (f₁ f₂ : L ⟶ I) (hf : f₁ = f₂) (y : Y₁.fam.fiber f₁),
              m f₂ (cast (congrArg Y₁.fam.fiber hf) y) = cast (congrArg Y₂.fam.fiber hf) (m f₁ y) := by
            rintro _ _ rfl _; rfl
          rw [hcast _ _ hg]
          congr 1
          exact hm_comp g₀ φ _ _ _ _ _ _ (fun σ hσ => ih (σ ≫ g₀) (u.val σ hσ)) (ih _ a₀)
  induction a using Quot.ind with
  | _ p =>
  rcases p with ⟨n, x⟩
  exact hstage n f x

/-! ## 6. Dependent Eliminator `fibReplInd` into `DepFibFam.{0}` -/

/-- Map a stage-`n` tube to a dependent tube in `P` over the filled line `a_line` in `fibReplFam X`. -/
def mapDepTube {I J : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X)) (n : ℕ)
    (fn : ∀ {K : CubeCat} (f : K ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
      P.fam.fiber f ((fibReplSeq X).incl n f a))
    (hfn : ∀ {L K : CubeCat} (σ : L ⟶ K) (f : K ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
      HEq (P.fam.restr σ f (fn f a)) (fn (σ ≫ f) (((fibReplSeq X).fam n).restr σ f a)))
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube ((fibReplSeq X).fam n) g φ)
    (a₀ : ((fibReplSeq X).fam n).fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    DepTube P.fam g
      ((fibReplFam X).comp.fill g φ ((fibReplSeq X).inclPartial n u)
        ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
        (fun {K} σ hσ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr, hagree σ hσ]; rfl))
      φ where
  val {K} σ hσ :=
    cast (congrArg (P.fam.fiber (σ ≫ g))
      ((fibReplFam X).comp.fill_tube g φ ((fibReplSeq X).inclPartial n u)
        ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
        (fun {L} τ hτ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr, hagree τ hτ]; rfl) σ hσ).symm)
      (fn (σ ≫ g) (u.val σ hσ))
  nat {L K} h σ hσ := by
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have hcast : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (σ ≫ g)) (ha : a₁ = a₂)
        (b : P.fam.fiber (σ ≫ g) a₁),
        HEq (P.fam.restr h (σ ≫ g) (cast (congrArg (P.fam.fiber (σ ≫ g)) ha) b))
          (P.fam.restr h (σ ≫ g) b) := by
      rintro _ _ rfl _; rfl
    refine (hcast _ _ ((fibReplFam X).comp.fill_tube g φ ((fibReplSeq X).inclPartial n u)
        ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
        (fun {M} τ hτ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr, hagree τ hτ]; rfl) σ hσ).symm _).trans ?_
    refine (hfn h (σ ≫ g) (u.val σ hσ)).trans ?_
    rw [u.nat]; rfl

/-- Helper: evaluate dependent `hcomp` in `P` over the filled line of `(g, φ, u, a₀)`. -/
def evalDepHcomp {I J : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X)) (n : ℕ)
    (fn : ∀ {K : CubeCat} (f : K ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
      P.fam.fiber f ((fibReplSeq X).incl n f a))
    (hfn : ∀ {L K : CubeCat} (σ : L ⟶ K) (f : K ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
      HEq (P.fam.restr σ f (fn f a)) (fn (σ ≫ f) (((fibReplSeq X).fam n).restr σ f a)))
    {f : J ⟶ I}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (hg : CubeCat.face1 J ≫ g = f)
    (φ : Face J.dim) (u : Tube ((fibReplSeq X).fam n) g φ)
    (a₀ : ((fibReplSeq X).fam n).fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      ((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    P.fam.fiber f ((fibReplSeq X).incl (n + 1) f (Quot.mk _ (RawStep.hcomp g hg φ u a₀ hagree))) :=
  let u_col := (fibReplSeq X).inclPartial n u
  let a₀_col := (fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀
  let hagree_col : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      (fibReplFam X).fam.restr σ (CubeCat.face0 J ≫ g) a₀_col = (Tube.at0 u_col).val σ hσ :=
    fun {K} σ hσ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr, hagree σ hσ]; rfl
  let a_line := (fibReplFam X).comp.fill g φ u_col a₀_col hagree_col
  let b₀ : P.fam.fiber (CubeCat.face0 J ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 J) g a_line) :=
    cast (congrArg (P.fam.fiber (CubeCat.face0 J ≫ g))
      ((fibReplFam X).comp.fill_face0 g φ u_col a₀_col hagree_col).symm)
      (fn (CubeCat.face0 J ≫ g) a₀)
  let dt := mapDepTube X P n fn hfn g φ u a₀ hagree
  let hdep_agree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      HEq (P.fam.restr σ (CubeCat.face0 J ≫ g) b₀) (dt.at0 σ hσ) := by
    intro K σ hσ
    dsimp only [b₀, dt, DepTube.at0, mapDepTube]
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have hcast : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (CubeCat.face0 J ≫ g)) (ha : a₁ = a₂)
        (b : P.fam.fiber (CubeCat.face0 J ≫ g) a₁),
        HEq (P.fam.restr σ (CubeCat.face0 J ≫ g) (cast (congrArg (P.fam.fiber (CubeCat.face0 J ≫ g)) ha) b))
          (P.fam.restr σ (CubeCat.face0 J ≫ g) b) := by
      rintro _ _ rfl _; rfl
    refine (hcast _ _ ((fibReplFam X).comp.fill_face0 g φ u_col a₀_col hagree_col).symm _).trans ((hfn σ (CubeCat.face0 J ≫ g) a₀).trans ?_)
    have haux : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂)
        (x₁ : ((fibReplSeq X).fam n).fiber f₁) (x₂ : ((fibReplSeq X).fam n).fiber f₂),
        HEq x₁ x₂ → HEq (fn f₁ x₁) (fn f₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux (σ ≫ CubeCat.face0 J ≫ g) ((σ ≫ CubeCat.face0 J) ≫ g) (Category.assoc ..).symm _ _
      (heq_of_eq (hagree σ hσ))
  let res := P.comp.comp g a_line φ dt b₀ hdep_agree
  have hface1 : HEq ((fibReplFam X).fam.restr (CubeCat.face1 J) g a_line)
      ((fibReplSeq X).incl (n + 1) f (Quot.mk _ (RawStep.hcomp g hg φ u a₀ hagree))) := by
    have h1 := (fibReplFam X).comp.fill_face1 g φ u_col a₀_col hagree_col
    have h2 := fibReplComp_incl X n g φ u a₀ hagree
    subst hg
    exact heq_of_eq (h1.trans h2)
  have hfib_eq : P.fam.fiber (CubeCat.face1 J ≫ g) ((fibReplFam X).fam.restr (CubeCat.face1 J) g a_line) =
      P.fam.fiber f ((fibReplSeq X).incl (n + 1) f (Quot.mk _ (RawStep.hcomp g hg φ u a₀ hagree))) := by
    subst hg; rw [eq_of_heq hface1]
  cast hfib_eq res

/-- Evaluate a `RawStep` into `P.fam.fiber f ((fibReplSeq X).incl (n + 1) f (Quot.mk _ r))`. -/
def evalDepRaw {I J : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X)) (n : ℕ)
    (fn : ∀ {K : CubeCat} (f : K ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
      P.fam.fiber f ((fibReplSeq X).incl n f a))
    (hfn : ∀ {L K : CubeCat} (σ : L ⟶ K) (f : K ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
      HEq (P.fam.restr σ f (fn f a)) (fn (σ ≫ f) (((fibReplSeq X).fam n).restr σ f a)))
    (f : J ⟶ I) (r : RawStep ((fibReplSeq X).fam n) f) :
    P.fam.fiber f ((fibReplSeq X).incl (n + 1) f (Quot.mk _ r)) :=
  match r with
  | .incl a =>
      cast (congrArg (P.fam.fiber f) ((fibReplSeq X).incl_step n f a).symm) (fn f a)
  | .hcomp g hg φ u a₀ hagree => evalDepHcomp X P n fn hfn g hg φ u a₀ hagree

/-- Stage-`n` dependent induction bundle into `P : DepFibFam.{0} (fibReplFam X)`. -/
structure IndStage {I : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X)) (n : ℕ) where
  fn : ∀ {J : CubeCat} (f : J ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
    P.fam.fiber f ((fibReplSeq X).incl n f a)
  nat : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (a : ((fibReplSeq X).fam n).fiber f),
    HEq (P.fam.restr σ f (fn f a)) (fn (σ ≫ f) (((fibReplSeq X).fam n).restr σ f a))
  compat_hcomp : ∀ {J : CubeCat} {f : J ⟶ I} (x y : RawStep ((fibReplSeq X).fam n) f),
    (fibStage X n).nextExtra x y →
    HEq (evalDepRaw X P n fn nat f x) (evalDepRaw X P n fn nat f y)

def indStageZero {I : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X))
    (s : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f), P.fam.fiber f (fibReplEta X f x))
    (hs : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ f x))) :
    IndStage X P 0 where
  fn := s
  nat := hs
  compat_hcomp _ _ h := False.elim h

theorem depComp_heq {I J : CubeCat} {A : FibFam.{0} I} {P : DepFibFam.{0} A}
    {g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ I} (hg : g₁ = g₂)
    {a₁ : A.fam.fiber g₁} {a₂ : A.fam.fiber g₂} (ha : HEq a₁ a₂)
    {φ₁ φ₂ : Face J.dim} (hφ : φ₁ = φ₂)
    {u₁ : DepTube P.fam g₁ a₁ φ₁} {u₂ : DepTube P.fam g₂ a₂ φ₂} (hu : HEq u₁ u₂)
    {b₁ : P.fam.fiber (CubeCat.face0 J ≫ g₁) (A.fam.restr (CubeCat.face0 J) g₁ a₁)}
    {b₂ : P.fam.fiber (CubeCat.face0 J ≫ g₂) (A.fam.restr (CubeCat.face0 J) g₂ a₂)} (hb : HEq b₁ b₂)
    {h₁ h₂} :
    HEq (P.comp.comp g₁ a₁ φ₁ u₁ b₁ h₁) (P.comp.comp g₂ a₂ φ₂ u₂ b₂ h₂) := by
  subst hg; cases eq_of_heq ha; subst hφ; cases eq_of_heq hu; cases eq_of_heq hb; rfl

theorem depTube_heq {I J : CubeCat} {A : HSFam.{0} I} {B : DepHSFam.{0} A}
    {g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ I} (hg : g₁ = g₂)
    {a₁ : A.fiber g₁} {a₂ : A.fiber g₂} (ha : HEq a₁ a₂)
    {φ₁ φ₂ : Face J.dim} (hφ : φ₁ = φ₂)
    {u₁ : DepTube B g₁ a₁ φ₁} {u₂ : DepTube B g₂ a₂ φ₂}
    (h : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one)
      (h₁ : (Face.subst (CubeCat.wk J) φ₁).holds σ)
      (h₂ : (Face.subst (CubeCat.wk J) φ₂).holds σ),
      HEq (u₁.val σ h₁) (u₂.val σ h₂)) :
    HEq u₁ u₂ := by
  subst hg; cases eq_of_heq ha; subst hφ
  exact heq_of_eq (DepPartialElem.ext (fun σ hσ => eq_of_heq (h σ hσ hσ)))

private theorem eqRec_eq_of_heq {α : Sort _} {P : α → Sort _} {a b : α} (h : a = b)
    {x : P a} {y : P b} (hxy : HEq x y) :
    (h ▸ x) = y := by
  subst h; exact eq_of_heq hxy

def indStageSucc {I : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X)) (n : ℕ)
    (R : IndStage X P n) : IndStage X P (n + 1) :=
  let fn' : ∀ {J : CubeCat} (f : J ⟶ I) (a : ((fibReplSeq X).fam (n + 1)).fiber f),
      P.fam.fiber f ((fibReplSeq X).incl (n + 1) f a) :=
    fun {J} f a => @Quot.rec _ _ (fun z => P.fam.fiber f ((fibReplSeq X).incl (n + 1) f z))
      (evalDepRaw X P n R.fn R.nat f) (fun x y h => by
      have hheq : HEq (evalDepRaw X P n R.fn R.nat f x) (evalDepRaw X P n R.fn R.nat f y) := by
        cases h with
        | extra hx => exact R.compat_hcomp x y hx
        | face g hg φ hφ u a₀ hagree =>
          dsimp only [evalDepRaw, evalDepHcomp]
          refine (cast_heq _ _).trans ?_
          refine ((P.fam.restr_id _ _ _).symm.trans ((P.comp.comp_face g _ φ _ _ _ (𝟙 J) hφ).trans ?_)).trans (cast_heq _ _).symm
          dsimp only [DepTube.at1, mapDepTube]
          refine (cast_heq _ _).trans ?_
          have haux : ∀ (f₁ f₂ : J ⟶ I) (hf : f₁ = f₂)
              (x₁ : ((fibReplSeq X).fam n).fiber f₁) (x₂ : ((fibReplSeq X).fam n).fiber f₂),
              HEq x₁ x₂ → HEq (R.fn f₁ x₁) (R.fn f₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact haux _ _ (by rw [Category.id_comp, hg]) _ _ (cast_heq _ _).symm
      have hrec : ∀ {a b : ((fibReplSeq X).fam (n + 1)).fiber f} (he : a = b)
          (u : P.fam.fiber f ((fibReplSeq X).incl (n + 1) f a))
          (v : P.fam.fiber f ((fibReplSeq X).incl (n + 1) f b)),
          HEq u v → (he ▸ u) = v := by
        rintro _ _ rfl _ _ huv; exact eq_of_heq huv
      exact hrec (Quot.sound h) _ _ hheq) a
  let nat' : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (a : ((fibReplSeq X).fam (n + 1)).fiber f),
      HEq (P.fam.restr σ f (fn' f a)) (fn' (σ ≫ f) (((fibReplSeq X).fam (n + 1)).restr σ f a)) := by
    intro K J σ f a
    induction a using Quot.ind with
    | _ r =>
    cases r with
    | incl x =>
      change HEq (P.fam.restr σ f (cast _ (R.fn f x))) (cast _ (R.fn (σ ≫ f) (((fibReplSeq X).fam n).restr σ f x)))
      have hcast : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber f) (ha : a₁ = a₂) (b : P.fam.fiber f a₁),
          HEq (P.fam.restr σ f (cast (congrArg (P.fam.fiber f) ha) b)) (P.fam.restr σ f b) := by
        rintro _ _ rfl _; rfl
      exact (hcast _ _ ((fibReplSeq X).incl_step n f x).symm _).trans ((R.nat σ f x).trans (cast_heq _ _).symm)
    | hcomp g hg φ u a₀ hagree =>
      change HEq (P.fam.restr σ f (evalDepHcomp X P n R.fn R.nat g hg φ u a₀ hagree))
        (evalDepHcomp X P n R.fn R.nat (cubeLift σ ≫ g) _ (Face.subst σ φ) (Tube.pull σ u) _ _)
      dsimp only [evalDepHcomp]
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hcast : ∀ (f₁ f₂ : J ⟶ I) (hf : f₁ = f₂)
          (a₁ : (fibReplFam X).fam.fiber f₁) (a₂ : (fibReplFam X).fam.fiber f₂) (ha : HEq a₁ a₂)
          (b : P.fam.fiber f₁ a₁),
          HEq (P.fam.restr σ f₂ (cast (by subst hf; cases eq_of_heq ha; rfl : P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂) b))
            (P.fam.restr σ f₁ b) := by
        rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
      have hface1 : HEq ((fibReplFam X).fam.restr (CubeCat.face1 J) g
            ((fibReplFam X).comp.fill g φ ((fibReplSeq X).inclPartial n u)
              ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
              (fun {L} τ hτ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr]; erw [hagree τ hτ]; rfl)))
          ((fibReplSeq X).incl (n + 1) f (Quot.mk _ (RawStep.hcomp g hg φ u a₀ hagree))) := by
        have h1 := (fibReplFam X).comp.fill_face1 g φ ((fibReplSeq X).inclPartial n u)
          ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
          (fun {L} τ hτ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr]; erw [hagree τ hτ]; rfl)
        have h2 := fibReplComp_incl X n g φ u a₀ hagree
        have haux : ∀ (f' : J ⟶ I) (hg' : CubeCat.face1 J ≫ g = f'),
            HEq ((fibReplFam X).fam.restr (CubeCat.face1 J) g
                ((fibReplFam X).comp.fill g φ ((fibReplSeq X).inclPartial n u)
                  ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
                  (fun {L} τ hτ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr]; erw [hagree τ hτ]; rfl)))
              ((fibReplSeq X).incl (n + 1) f' (Quot.mk _ (RawStep.hcomp g hg' φ u a₀ hagree))) := by
          rintro _ rfl; exact heq_of_eq (h1.trans h2)
        exact haux f hg
      refine (hcast _ _ hg _ _ hface1 _).trans ?_
      -- Apply `P.comp.comp_natural`!
      let u_col := (fibReplSeq X).inclPartial n u
      let a₀_col := (fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀
      let hagree_col : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : φ.holds τ),
          (fibReplFam X).fam.restr τ (CubeCat.face0 J ≫ g) a₀_col = (Tube.at0 u_col).val τ hτ :=
        fun {L} τ hτ => by dsimp only [fibReplFam]; rw [(fibReplSeq X).incl_restr]; erw [hagree τ hτ]; rfl
      let a_line := (fibReplFam X).comp.fill g φ u_col a₀_col hagree_col
      let dt := mapDepTube X P n R.fn R.nat g φ u a₀ hagree
      let b₀ : P.fam.fiber (CubeCat.face0 J ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 J) g a_line) :=
        cast (congrArg (P.fam.fiber (CubeCat.face0 J ≫ g))
          ((fibReplFam X).comp.fill_face0 g φ u_col a₀_col hagree_col).symm)
          (R.fn (CubeCat.face0 J ≫ g) a₀)
      let u_pull_col : Tube (fibReplFam X).fam (cubeLift σ ≫ g) (Face.subst σ φ) :=
        (fibReplSeq X).inclPartial n (Tube.pull σ u)
      let a₀_pull : ((fibReplSeq X).fam n).fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g) :=
        cast (congrArg ((fibReplSeq X).fam n).fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
          (((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀)
      let hagree_pull_col : ∀ {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst σ φ).holds τ),
          (fibReplFam X).fam.restr τ (CubeCat.face0 K ≫ cubeLift σ ≫ g)
            ((fibReplSeq X).incl n (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₀_pull) =
            (Tube.at0 u_pull_col).val τ hτ := by
        intro L τ hτ
        dsimp only [fibReplFam, a₀_pull, u_pull_col]
        rw [(fibReplSeq X).incl_restr]
        have hcast' : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : ((fibReplSeq X).fam n).fiber f₁),
            HEq (((fibReplSeq X).fam n).restr τ f₂ (cast (congrArg ((fibReplSeq X).fam n).fiber hf) x))
              (((fibReplSeq X).fam n).restr τ f₁ x) := by rintro _ _ rfl _; rfl
        have heq_a : ((fibReplSeq X).fam n).restr τ (CubeCat.face0 K ≫ cubeLift σ ≫ g)
              (cast (congrArg ((fibReplSeq X).fam n).fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
                (((fibReplSeq X).fam n).restr σ (CubeCat.face0 J ≫ g) a₀)) =
            (Tube.pull σ u).at0.val τ hτ := by
          refine eq_of_heq ((hcast' _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _).trans ?_)
          refine (heq_of_eq (((fibReplSeq X).fam n).restr_comp τ σ (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
          have hτ' : φ.holds (τ ≫ σ) := by rw [Face.holds_subst_iff] at hτ; exact hτ
          refine (heq_of_eq (hagree (τ ≫ σ) hτ')).trans ?_
          dsimp only [Tube.at0, Tube.pull]
          have haux : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
              (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
              (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
              HEq (u.val ρ₁ h₁') (u.val ρ₂ h₂') := by rintro _ _ rfl _ _; rfl
          exact haux ((τ ≫ σ) ≫ CubeCat.face0 J) ((τ ≫ CubeCat.face0 K) ≫ cubeLift σ)
            (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _
        rw [heq_a]; rfl
      -- Use `fill_natural` to identify `restr (cubeLift σ) a_line` with the pulled-back filler!
      have hfill_nat : (fibReplFam X).fam.restr (cubeLift σ) g a_line =
          (fibReplFam X).comp.fill (cubeLift σ ≫ g) (Face.subst σ φ)
            u_pull_col
            ((fibReplSeq X).incl n (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₀_pull)
            hagree_pull_col := by
        rw [(fibReplFam X).comp.fill_natural σ g φ u_col a₀_col hagree_col]
        have hfill_cong : ∀ (t₁ t₂ : Tube (fibReplFam X).fam (cubeLift σ ≫ g) (Face.subst σ φ))
            (_ : t₁ = t₂)
            (x₁ x₂ : (fibReplFam X).fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g)) (_ : x₁ = x₂)
            h₁ h₂,
            (fibReplFam X).comp.fill (cubeLift σ ≫ g) (Face.subst σ φ) t₁ x₁ h₁ =
              (fibReplFam X).comp.fill (cubeLift σ ≫ g) (Face.subst σ φ) t₂ x₂ h₂ := by
          rintro _ _ rfl _ _ rfl _ _; rfl
        refine hfill_cong _ _ ?_ _ _ ?_ _ _
        · ext L τ hτ; rfl
        · apply eq_of_heq
          refine (cast_heq _ _).trans ?_
          dsimp only [fibReplFam, a₀_col, a₀_pull]
          rw [(fibReplSeq X).incl_restr]
          have hcast' : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : ((fibReplSeq X).fam n).fiber f₁),
              HEq ((fibReplSeq X).incl n f₁ x)
                ((fibReplSeq X).incl n f₂ (cast (congrArg ((fibReplSeq X).fam n).fiber hf) x)) := by
            rintro _ _ rfl _; rfl
          exact hcast' _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _
      -- Define `b₀'` for `P.comp.comp_natural` by transporting along `hfill_nat`!
      let b₀_rhs : P.fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g)
          ((fibReplFam X).fam.restr (CubeCat.face0 K) (cubeLift σ ≫ g)
            ((fibReplFam X).comp.fill (cubeLift σ ≫ g) (Face.subst σ φ)
              u_pull_col ((fibReplSeq X).incl n (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₀_pull) hagree_pull_col)) :=
        cast (congrArg (P.fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g))
          ((fibReplFam X).comp.fill_face0 (cubeLift σ ≫ g) (Face.subst σ φ)
            u_pull_col ((fibReplSeq X).incl n (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₀_pull) hagree_pull_col).symm)
          (R.fn (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₀_pull)
      let b₀' : P.fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g)
          ((fibReplFam X).fam.restr (CubeCat.face0 K) (cubeLift σ ≫ g)
            ((fibReplFam X).fam.restr (cubeLift σ) g a_line)) :=
        cast (by rw [hfill_nat]) b₀_rhs
      have hb₀' : HEq b₀' (P.fam.restr σ (CubeCat.face0 J ≫ g) b₀) := by
        dsimp only [b₀', b₀_rhs, b₀]
        refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        have hcast1 : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (CubeCat.face0 J ≫ g)) (ha : a₁ = a₂)
            (b : P.fam.fiber (CubeCat.face0 J ≫ g) a₁),
            HEq (P.fam.restr σ (CubeCat.face0 J ≫ g) b)
              (P.fam.restr σ (CubeCat.face0 J ≫ g) (cast (congrArg (P.fam.fiber (CubeCat.face0 J ≫ g)) ha) b)) := by
          rintro _ _ rfl _; rfl
        refine (?_ : HEq _ _).trans ((R.nat σ (CubeCat.face0 J ≫ g) a₀).symm.trans
          (hcast1 _ _ ((fibReplFam X).comp.fill_face0 g φ u_col a₀_col hagree_col).symm _))
        have haux : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂)
            (x₁ : ((fibReplSeq X).fam n).fiber f₁) (x₂ : ((fibReplSeq X).fam n).fiber f₂),
            HEq x₁ x₂ → HEq (R.fn f₁ x₁) (R.fn f₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) _ _ (cast_heq _ _)
      have hdt_heq : HEq (dt.pull σ)
          (mapDepTube X P n R.fn R.nat (cubeLift σ ≫ g) (Face.subst σ φ) (Tube.pull σ u) a₀_pull
            (fun {L} τ hτ => by
              have hcast' : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : ((fibReplSeq X).fam n).fiber f₁),
                  HEq (((fibReplSeq X).fam n).restr τ f₂ (cast (congrArg ((fibReplSeq X).fam n).fiber hf) x))
                    (((fibReplSeq X).fam n).restr τ f₁ x) := by rintro _ _ rfl _; rfl
              refine eq_of_heq ((hcast' _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _).trans ?_)
              refine (heq_of_eq (((fibReplSeq X).fam n).restr_comp τ σ (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
              have hτ' : φ.holds (τ ≫ σ) := by rw [Face.holds_subst_iff] at hτ; exact hτ
              refine (heq_of_eq (hagree (τ ≫ σ) hτ')).trans ?_
              dsimp only [Tube.at0, Tube.pull]
              have haux : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
                  (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
                  (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
                  HEq (u.val ρ₁ h₁') (u.val ρ₂ h₂') := by rintro _ _ rfl _ _; rfl
              exact haux ((τ ≫ σ) ≫ CubeCat.face0 J) ((τ ≫ CubeCat.face0 K) ≫ cubeLift σ)
                (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _)) := by
        refine depTube_heq rfl (heq_of_eq hfill_nat) rfl ?_
        intro L τ h₁ h₂
        dsimp only [DepTube.pull, dt, mapDepTube, Tube.pull]
        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      have hagree' : ∀ {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst σ φ).holds τ),
          HEq (P.fam.restr τ (CubeCat.face0 K ≫ cubeLift σ ≫ g) b₀') ((dt.pull σ).at0 τ hτ) := by
        intro L τ hτ
        have hcast2 : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g))
            (ha : a₁ = a₂) (b : P.fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₁),
            HEq (P.fam.restr τ (CubeCat.face0 K ≫ cubeLift σ ≫ g)
              (cast (congrArg (P.fam.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g)) ha) b))
              (P.fam.restr τ (CubeCat.face0 K ≫ cubeLift σ ≫ g) b) := by
          rintro _ _ rfl _; rfl
        refine (hcast2 _ _ (congrArg ((fibReplFam X).fam.restr (CubeCat.face0 K) (cubeLift σ ≫ g)) hfill_nat.symm) _).trans ?_
        dsimp only [b₀_rhs, DepTube.at0, DepTube.pull, dt, mapDepTube]
        refine (hcast2 _ _ ((fibReplFam X).comp.fill_face0 (cubeLift σ ≫ g) (Face.subst σ φ)
            u_pull_col ((fibReplSeq X).incl n (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₀_pull) hagree_pull_col).symm _).trans ?_
        refine (R.nat τ (CubeCat.face0 K ≫ cubeLift σ ≫ g) a₀_pull).trans ?_
        refine (?_ : HEq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm
        have haux : ∀ (f₁ f₂ : L ⟶ I) (hf : f₁ = f₂)
            (x₁ : ((fibReplSeq X).fam n).fiber f₁) (x₂ : ((fibReplSeq X).fam n).fiber f₂),
            HEq x₁ x₂ → HEq (R.fn f₁ x₁) (R.fn f₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        refine haux _ _ (by rw [← Category.assoc, ← face0_cubeLift]; simp only [Category.assoc]) _ _ ?_
        have hcast3 : ∀ (f₁ f₂ : K ⟶ I) (hf : f₁ = f₂) (x : ((fibReplSeq X).fam n).fiber f₁),
            HEq (((fibReplSeq X).fam n).restr τ f₂ (cast (congrArg ((fibReplSeq X).fam n).fiber hf) x))
              (((fibReplSeq X).fam n).restr τ f₁ x) := by rintro _ _ rfl _; rfl
        refine (hcast3 _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _).trans ?_
        refine (heq_of_eq (((fibReplSeq X).fam n).restr_comp τ σ (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
        have hτ' : φ.holds (τ ≫ σ) := by rw [Face.holds_subst_iff] at hτ; exact hτ
        refine (heq_of_eq (hagree (τ ≫ σ) hτ')).trans ?_
        dsimp only [Tube.at0]
        have haux2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
            (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
            (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
            HEq (u.val ρ₁ h₁') (u.val ρ₂ h₂') := by rintro _ _ rfl _ _; rfl
        exact haux2 ((τ ≫ σ) ≫ CubeCat.face0 J) ((τ ≫ CubeCat.face0 K) ≫ cubeLift σ)
          (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _
      exact (P.comp.comp_natural σ g a_line φ dt b₀ _ b₀' hb₀' hagree').trans
        (depComp_heq rfl (heq_of_eq hfill_nat) rfl hdt_heq (cast_heq _ _))
  { fn := fn'
    nat := nat'
    compat_hcomp := by
      intro J f x y ⟨g, hg, φ, u, a₀, hagree, hx, hy⟩
      subst hx; subst hy
      dsimp only [evalDepRaw, evalDepHcomp]
      -- Both sides use the EXACT SAME `a_line`, `dt`, `b₀` because `incl (n+1) (step n x) = incl n x`!
      have htube_col : (fibReplSeq X).inclPartial (n + 1)
            (mapTube (fun f a => Quot.mk _ (RawStep.incl a)) (fun _ _ _ => rfl) u) =
          (fibReplSeq X).inclPartial n u := by
        ext K σ hσ; exact (fibReplSeq X).incl_step n _ _
      have ha₀_col : (fibReplSeq X).incl (n + 1) (CubeCat.face0 J ≫ g) (Quot.mk _ (RawStep.incl a₀)) =
          (fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀ :=
        (fibReplSeq X).incl_step n _ _
      have hfill_eq :
          (fibReplFam X).comp.fill g φ ((fibReplSeq X).inclPartial n u)
            ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀)
            (fun {K} σ hσ => by
              change (fibReplSeq X).colim.restr σ (CubeCat.face0 J ≫ g)
                ((fibReplSeq X).incl n (CubeCat.face0 J ≫ g) a₀) = _
              rw [(fibReplSeq X).incl_restr]; erw [hagree σ hσ]; rfl) =
          (fibReplFam X).comp.fill g φ
            ((fibReplSeq X).inclPartial (n + 1)
              (mapTube (fun f a => Quot.mk _ (RawStep.incl a)) (fun _ _ _ => rfl) u))
            ((fibReplSeq X).incl (n + 1) (CubeCat.face0 J ≫ g) (Quot.mk _ (RawStep.incl a₀)))
            (fun {K} σ hσ => by
              change (fibReplSeq X).colim.restr σ (CubeCat.face0 J ≫ g)
                ((fibReplSeq X).incl (n + 1) (CubeCat.face0 J ≫ g) ((fibReplSeq X).step n _ a₀)) = _
              rw [(fibReplSeq X).incl_step, (fibReplSeq X).incl_restr]
              erw [hagree σ hσ]
              exact ((fibReplSeq X).incl_step n _ _).symm) := by
        have hcong : ∀ (t₁ t₂ : Tube (fibReplFam X).fam g φ) (_ : t₁ = t₂)
            (x₁ x₂ : (fibReplFam X).fam.fiber (CubeCat.face0 J ≫ g)) (_ : x₁ = x₂) h₁ h₂,
            (fibReplFam X).comp.fill g φ t₁ x₁ h₁ = (fibReplFam X).comp.fill g φ t₂ x₂ h₂ := by
          rintro _ _ rfl _ _ rfl _ _; rfl
        exact hcong _ _ htube_col.symm _ _ ha₀_col.symm _ _
      refine ((cast_heq _ _).trans ((cast_heq _ _).trans (?_ : HEq _ _))).trans (cast_heq _ _).symm
      refine depComp_heq rfl (heq_of_eq hfill_eq) rfl ?_ ?_
      · refine depTube_heq rfl (heq_of_eq hfill_eq) rfl ?_
        intro K σ h₁ h₂
        dsimp only [mapDepTube, mapTube]
        exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
      · exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm) }

def indStage {I : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X))
    (s : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f), P.fam.fiber f (fibReplEta X f x))
    (hs : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ f x))) :
    (n : ℕ) → IndStage X P n
  | 0 => indStageZero X P s hs
  | n + 1 => indStageSucc X P n (indStage X P s hs n)

theorem indStage_shiftTo {I J : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X))
    (s : ∀ {K : CubeCat} (f : K ⟶ I) (x : X.fiber f), P.fam.fiber f (fibReplEta X f x))
    (hs : ∀ {L K : CubeCat} (σ : L ⟶ K) (f : K ⟶ I) (x : X.fiber f),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ f x)))
    {n m : ℕ} (h : n ≤ m) (f : J ⟶ I) (a : ((fibReplSeq X).fam n).fiber f) :
    HEq ((indStage X P s hs m).fn f ((fibReplSeq X).shiftTo h f a))
      ((indStage X P s hs n).fn f a) := by
  induction h with
  | refl => rw [(fibReplSeq X).shiftTo_refl n]
  | @step k hnk ih =>
    rw [shiftTo_step_succ (fibReplSeq X) hnk]
    exact (cast_heq _ ((indStage X P s hs k).fn f ((fibReplSeq X).shiftTo hnk f a))).trans ih

/-- Universal dependent eliminator `fibReplInd` into ANY dependent fibrant family
    `P : DepFibFam.{0} (fibReplFam X)`. -/
def fibReplInd {I : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X))
    (s : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f), P.fam.fiber f (fibReplEta X f x))
    (hs : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ f x)))
    {J : CubeCat} (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f) :
    P.fam.fiber f a :=
  Quot.rec (fun p => (indStage X P s hs p.1).fn f p.2) (by
    rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨k, h₁, h₂, heq⟩
    have hheq : HEq ((indStage X P s hs n₁).fn f x₁) ((indStage X P s hs n₂).fn f x₂) := by
      have h1 := indStage_shiftTo X P s hs h₁ f x₁
      have h2 := indStage_shiftTo X P s hs h₂ f x₂
      exact h1.symm.trans ((by rw [heq] : HEq _ _).trans h2)
    exact eqRec_eq_of_heq (Quot.sound ⟨k, h₁, h₂, heq⟩) hheq) a

/-- Strict β-rule: `fibReplInd` on `fibReplEta` computes strictly to `s`! -/
theorem fibReplInd_eta {I : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X))
    (s : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f), P.fam.fiber f (fibReplEta X f x))
    (hs : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ f x)))
    {J : CubeCat} (f : J ⟶ I) (x : X.fiber f) :
    fibReplInd X P s hs f (fibReplEta X f x) = s f x :=
  rfl

/-- Naturality of `fibReplInd`. -/
theorem fibReplInd_restr {I K J : CubeCat} (X : HSFam.{0} I)
    (P : DepFibFam.{0} (fibReplFam X))
    (s : ∀ {L : CubeCat} (f : L ⟶ I) (x : X.fiber f), P.fam.fiber f (fibReplEta X f x))
    (hs : ∀ {M L : CubeCat} (σ : M ⟶ L) (f : L ⟶ I) (x : X.fiber f),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ f x)))
    (σ : K ⟶ J) (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f) :
    HEq (P.fam.restr σ f (fibReplInd X P s hs f a))
      (fibReplInd X P s hs (σ ≫ f) ((fibReplFam X).fam.restr σ f a)) := by
  induction a using Quot.ind with
  | _ p =>
  rcases p with ⟨n, x⟩
  exact (indStage X P s hs n).nat σ f x

end Cubical

end

end
