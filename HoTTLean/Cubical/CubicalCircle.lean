module

public import HoTTLean.Cubical.FibrantReplacement
public import HoTTLean.Cubical.SwanId

/-!
# Cubical Circle Higher Inductive Type (`cubicalS1`)

Constructs the genuine Kan-fibrant cubical circle `cubicalS1 : FibFam.{0} CubeCat.zero`
at universe level `0` as the universal CCHM fibrant replacement (`fibReplFam`) of the
presheaf circle `S1Pre`:

1. `pushToZero` / `fibReplRecOverZero` & `pushDepToZero` / `fibReplIndOverZero` —
   right-Kan pushforward from any base `K : CubeCat` to `CubeCat.zero`, enabling
   context-polymorphic non-dependent (`FibFam.{u} K`) and dependent (`DepFibFam.{0}`)
   elimination from any level-0 HIT `fibReplFam X` pulled back to context `K`.
2. `S1Pre : HSFam.{0} CubeCat.zero` — presheaf circle with `base` and `loop r`
   (`loop ⊥ = base`, `loop ⊤ = base`).
3. `cubicalS1 : FibFam.{0} CubeCat.zero := fibReplFam S1Pre` — Kan-fibrant circle at
   universe level `0`, with:
   - `cubicalS1Base` and `cubicalS1Loop` (plus `cubicalS1LoopPath` and `cubicalS1LoopSwan`),
   - Universe-polymorphic non-dependent eliminator `cubicalS1Rec` into any `Y : FibFam.{u} K`
     (including `fibU` at `u = 1`!) with strict `cubicalS1Rec_base` and `cubicalS1Rec_loop`,
   - Dependent eliminator `cubicalS1Ind` into any `P : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K))`
     with strict `cubicalS1Ind_base` and `cubicalS1Ind_loop`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace Cubical

open CategoryTheory

universe u

theorem cubeCat_toZero_eq {J : CubeCat} (f g : J ⟶ CubeCat.zero) : f = g :=
  funext fun i => Fin.elim0 i

theorem cubeLift_comp' {L K J : CubeCat} (h : L ⟶ K) (f : K ⟶ J) :
    cubeLift h ≫ cubeLift f = cubeLift (h ≫ f) := by
  apply CubeCat.prod_hom_ext
  · change (cubeLift h ≫ cubeLift f) ≫ CubeCat.wk J = cubeLift (h ≫ f) ≫ CubeCat.wk J
    rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc, cubeLift_wk]
  · have h1 : cubeLift f ≫ CubeCat.snd J CubeCat.one = CubeCat.snd K CubeCat.one := CubeCat.pair_snd ..
    have h2 : cubeLift h ≫ CubeCat.snd K CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
    have h3 : cubeLift (h ≫ f) ≫ CubeCat.snd J CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
    rw [Category.assoc, h1, h2, h3]

/-! ## 1. Context-Polymorphic Non-Dependent Elimination Over `CubeCat.zero` -/

/-- Right-Kan pushforward of `Y : HSFam.{u} K` to `CubeCat.zero`. -/
structure PushToZeroElem {K : CubeCat} (Y : HSFam.{u} K) (J : CubeCat) : Type u where
  val : ∀ {L : CubeCat} (_τ : L ⟶ J) (f : L ⟶ K), Y.fiber f
  nat : ∀ {M L : CubeCat} (h : M ⟶ L) (τ : L ⟶ J) (f : L ⟶ K),
    Y.restr h f (val τ f) = val (h ≫ τ) (h ≫ f)

theorem PushToZeroElem.ext {K J : CubeCat} {Y : HSFam.{u} K}
    {s₁ s₂ : PushToZeroElem Y J}
    (h : ∀ {L : CubeCat} (τ : L ⟶ J) (f : L ⟶ K), s₁.val τ f = s₂.val τ f) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext L τ f; exact h τ f

/-- `pushToZeroFam Y : HSFam.{u} CubeCat.zero`. -/
def pushToZeroFam {K : CubeCat} (Y : HSFam.{u} K) : HSFam.{u} CubeCat.zero where
  fiber {_} _ := PushToZeroElem Y _
  restr σ _ s :=
    { val := fun τ f => s.val (τ ≫ σ) f
      nat := fun h τ f => by rw [s.nat h (τ ≫ σ) f, Category.assoc] }
  restr_id _ s := by
    apply PushToZeroElem.ext; intro L τ f
    change s.val (τ ≫ 𝟙 _) f = s.val τ f; rw [Category.comp_id]
  restr_comp h σ _ s := by
    apply PushToZeroElem.ext; intro L τ f
    change s.val (τ ≫ h ≫ σ) f = s.val ((τ ≫ h) ≫ σ) f; rw [Category.assoc]

/-- Pulled-back tube in `Y` for `pushToZeroComp`. -/
def pushToZeroTube {K J L : CubeCat} (Y : FibFam.{u} K)
    {g : CubeCat.prod J CubeCat.one ⟶ CubeCat.zero} {φ : Face J.dim}
    (u : Tube (pushToZeroFam Y.fam) g φ) (τ : L ⟶ J) (f : L ⟶ K) :
    Tube Y.fam (CubeCat.wk L ≫ f) (Face.subst τ φ) where
  val {M} σ hσ :=
    (u.val (σ ≫ cubeLift τ) (by
      rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
      rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ)).val (𝟙 M) (σ ≫ CubeCat.wk L ≫ f)
  nat {M' M} h σ hσ := by
    rw [PushToZeroElem.nat]
    have hu := u.nat h (σ ≫ cubeLift τ) (by
      rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
      rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ)
    have hu' := congrArg (fun s : PushToZeroElem Y.fam M' => s.val (𝟙 M') (h ≫ σ ≫ CubeCat.wk L ≫ f)) hu
    dsimp only [pushToZeroFam] at hu'
    rw [Category.id_comp] at hu'
    rw [Category.comp_id]
    exact hu'.trans (by
      have haux : ∀ (ρ₁ ρ₂ : M' ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
          (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
          (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
          (u.val ρ₁ h₁).val (𝟙 M') (h ≫ σ ≫ CubeCat.wk L ≫ f) =
            (u.val ρ₂ h₂).val (𝟙 M') ((h ≫ σ) ≫ CubeCat.wk L ≫ f) := by
        rintro _ _ rfl _ _; rfl
      exact haux (h ≫ σ ≫ cubeLift τ) ((h ≫ σ) ≫ cubeLift τ) (Category.assoc ..).symm _ _)

/-- Agreement of the base and pulled-back tube for `pushToZeroComp`. -/
theorem pushToZeroAgree {K J L : CubeCat} (Y : FibFam.{u} K)
    {g : CubeCat.prod J CubeCat.one ⟶ CubeCat.zero} {φ : Face J.dim}
    (u : Tube (pushToZeroFam Y.fam) g φ)
    (a₀ : (pushToZeroFam Y.fam).fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {M : CubeCat} (σ : M ⟶ J) (hσ : φ.holds σ),
      (pushToZeroFam Y.fam).restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ)
    (τ : L ⟶ J) (f : L ⟶ K)
    {M : CubeCat} (σ : M ⟶ L) (hσ : (Face.subst τ φ).holds σ) :
    Y.fam.restr σ (CubeCat.face0 L ≫ CubeCat.wk L ≫ f)
        (cast (congrArg Y.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp] : f = CubeCat.face0 L ≫ CubeCat.wk L ≫ f))
          (a₀.val τ f)) =
      (pushToZeroTube Y u τ f).at0.val σ hσ := by
  have hf0 : f = CubeCat.face0 L ≫ CubeCat.wk L ≫ f := by
    rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]
  have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (x : Y.fam.fiber f₁),
      HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) x)) (Y.fam.restr σ f₁ x) := by
    rintro _ _ rfl _; rfl
  refine eq_of_heq ((hcast _ _ hf0 _).trans ?_)
  rw [a₀.nat σ τ f]
  have hσ' : φ.holds (σ ≫ τ) := by rw [Face.holds_subst_iff] at hσ; exact hσ
  have hag := congrArg (fun s : PushToZeroElem Y.fam M => s.val (𝟙 M) (σ ≫ f)) (hagree (σ ≫ τ) hσ')
  dsimp only [pushToZeroFam, Tube.at0] at hag
  rw [Category.id_comp] at hag
  refine (heq_of_eq hag).trans ?_
  dsimp only [Tube.at0, pushToZeroTube]
  have haux : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
      (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
      (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
      (f₁ f₂ : M ⟶ K) (_ : f₁ = f₂),
      HEq ((u.val ρ₁ h₁).val (𝟙 M) f₁) ((u.val ρ₂ h₂).val (𝟙 M) f₂) := by
    rintro _ _ rfl _ _ _ _ rfl; rfl
  exact haux ((σ ≫ τ) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 L) ≫ cubeLift τ)
    (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _
    (σ ≫ f) ((σ ≫ CubeCat.face0 L) ≫ CubeCat.wk L ≫ f)
    (by rw [Category.assoc, ← Category.assoc (f := CubeCat.face0 L), CubeCat.face0_wk, Category.id_comp])

/-- Kan composition structure on `pushToZeroFam Y.fam` inherited from `Y : FibFam.{u} K`. -/
def pushToZeroComp {K : CubeCat} (Y : FibFam.{u} K) : CompStruct (pushToZeroFam Y.fam) where
  comp {J} g φ u a₀ hagree :=
    { val := fun {L} τ f =>
        cast (congrArg Y.fam.fiber (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp] : CubeCat.face1 L ≫ CubeCat.wk L ≫ f = f))
          (Y.comp.comp (CubeCat.wk L ≫ f) (Face.subst τ φ) (pushToZeroTube Y u τ f)
            (cast (congrArg Y.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp] : f = CubeCat.face0 L ≫ CubeCat.wk L ≫ f))
              (a₀.val τ f))
            (pushToZeroAgree Y u a₀ hagree τ f))
      nat := fun {M L} h τ f => by
        apply eq_of_heq
        have hf0 : f = CubeCat.face0 L ≫ CubeCat.wk L ≫ f := by
          rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]
        have hf1 : CubeCat.face1 L ≫ CubeCat.wk L ≫ f = f := by
          rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (x : Y.fam.fiber f₁),
            HEq (Y.fam.restr h f₂ (cast (congrArg Y.fam.fiber hf) x)) (Y.fam.restr h f₁ x) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ hf1 _).trans ?_
        refine (Y.comp.comp_natural h (CubeCat.wk L ≫ f) (Face.subst τ φ)
          (pushToZeroTube Y u τ f) _ (pushToZeroAgree Y u a₀ hagree τ f)).trans ?_
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have hg_eq : cubeLift h ≫ CubeCat.wk L ≫ f = CubeCat.wk M ≫ h ≫ f := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        have hφ_eq : Face.subst h (Face.subst τ φ) = Face.subst (h ≫ τ) φ := by
          ext ρ; exact congrArg φ.1 (funext fun i => (K3.eval_subst h (τ i) ρ).symm)
        have hcomp_heq : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ K) (_ : g₁ = g₂)
            (φ₁ φ₂ : Face M.dim) (_ : φ₁ = φ₂)
            (t₁ : Tube Y.fam g₁ φ₁) (t₂ : Tube Y.fam g₂ φ₂) (_ : HEq t₁ t₂)
            (b₁ : Y.fam.fiber (CubeCat.face0 M ≫ g₁)) (b₂ : Y.fam.fiber (CubeCat.face0 M ≫ g₂)) (_ : HEq b₁ b₂)
            h₁ h₂, HEq (Y.comp.comp g₁ φ₁ t₁ b₁ h₁) (Y.comp.comp g₂ φ₂ t₂ b₂ h₂) := by
          rintro _ _ rfl _ _ rfl _ _ ht _ _ hb _ _; cases eq_of_heq ht; cases eq_of_heq hb; rfl
        refine hcomp_heq _ _ hg_eq _ _ hφ_eq _ _ ?_ _ _ ?_ _ _
        · have htube : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ K) (_ : g₁ = g₂)
              (φ₁ φ₂ : Face M.dim) (_ : φ₁ = φ₂)
              (t₁ : Tube Y.fam g₁ φ₁) (t₂ : Tube Y.fam g₂ φ₂),
              (∀ {N} (σ : N ⟶ CubeCat.prod M CubeCat.one)
                (h₁ : (Face.subst (CubeCat.wk M) φ₁).holds σ)
                (h₂ : (Face.subst (CubeCat.wk M) φ₂).holds σ),
                HEq (t₁.val σ h₁) (t₂.val σ h₂)) → HEq t₁ t₂ := by
            rintro _ _ rfl _ _ rfl t₁ t₂ ht
            exact heq_of_eq (PartialElem.ext (fun σ hσ => eq_of_heq (ht σ hσ hσ)))
          refine htube _ _ hg_eq _ _ hφ_eq _ _ ?_
          intro N σ h₁ h₂
          dsimp only [Tube.pull]
          have haux : ∀ (ρ₁ ρ₂ : N ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
              (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
              (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
              (f₁ f₂ : N ⟶ K) (_ : f₁ = f₂),
              HEq ((u.val ρ₁ h₁').val (𝟙 N) f₁) ((u.val ρ₂ h₂').val (𝟙 N) f₂) := by
            rintro _ _ rfl _ _ _ _ rfl; rfl
          exact haux ((σ ≫ cubeLift h) ≫ cubeLift τ) (σ ≫ cubeLift (h ≫ τ))
            (by rw [Category.assoc, cubeLift_comp']) _ _ _ _
            (by rw [Category.assoc, ← Category.assoc (f := cubeLift h), cubeLift_wk, Category.assoc])
        · refine (cast_heq _ _).trans ?_
          refine (hcast _ _ hf0 _).trans ?_
          rw [a₀.nat h τ f]
          exact (cast_heq _ _).symm }
  comp_face {J} g φ u a₀ hagree {L} σ hσ := by
    apply PushToZeroElem.ext; intro M τ f
    dsimp only [pushToZeroFam, Tube.at1]
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have hτ' : (Face.subst (τ ≫ σ) φ).holds (𝟙 M) := by
      rw [Face.holds_subst_iff, Category.id_comp]
      exact Face.holds_comp τ hσ
    have hcomp_eq : ∀ (x : Y.fam.fiber (CubeCat.face1 M ≫ CubeCat.wk M ≫ f)),
        HEq x (Y.fam.restr (𝟙 M) (CubeCat.face1 M ≫ CubeCat.wk M ≫ f) x) :=
      fun x => heq_of_eq (Y.fam.restr_id _ x).symm
    refine (hcomp_eq _).trans ?_
    rw [Y.comp.comp_face (CubeCat.wk M ≫ f) (Face.subst (τ ≫ σ) φ)
      (pushToZeroTube Y u (τ ≫ σ) f) _ (pushToZeroAgree Y u a₀ hagree (τ ≫ σ) f) (𝟙 M) hτ']
    dsimp only [Tube.at1, pushToZeroTube]
    have hρ : (𝟙 M ≫ CubeCat.face1 M) ≫ cubeLift (τ ≫ σ) = τ ≫ (σ ≫ CubeCat.face1 J) := by
      rw [Category.id_comp, face1_cubeLift, Category.assoc]
    have hf' : (𝟙 M ≫ CubeCat.face1 M) ≫ CubeCat.wk M ≫ f = f := by
      rw [Category.id_comp, ← Category.assoc, CubeCat.face1_wk, Category.id_comp]
    have hσ_f1 : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ CubeCat.face1 J) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ
    have haux : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
        (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
        (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
        (f₁ f₂ : M ⟶ K) (_ : f₁ = f₂),
        HEq ((u.val ρ₁ h₁).val (𝟙 M) f₁) ((u.val ρ₂ h₂).val (𝟙 M) f₂) := by
      rintro _ _ rfl _ _ _ _ rfl; rfl
    refine (haux _ _ hρ _ (Face.holds_comp τ hσ_f1) _ _ hf').trans ?_
    have hnat := congrArg (fun s : PushToZeroElem Y.fam M => s.val (𝟙 M) f) (u.nat τ (σ ≫ CubeCat.face1 J) hσ_f1)
    dsimp only [pushToZeroFam] at hnat
    rw [Category.id_comp] at hnat
    exact heq_of_eq hnat.symm
  comp_natural {L J} σ g φ u a₀ hagree := by
    apply heq_of_eq
    apply PushToZeroElem.ext; intro M τ f
    dsimp only [pushToZeroFam]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hφ_eq : Face.subst (τ ≫ σ) φ = Face.subst τ (Face.subst σ φ) := by
      ext ρ; exact congrArg φ.1 (funext fun i => K3.eval_subst τ (σ i) ρ)
    have hcomp_heq : ∀ (φ₁ φ₂ : Face M.dim) (_ : φ₁ = φ₂)
        (t₁ : Tube Y.fam (CubeCat.wk M ≫ f) φ₁) (t₂ : Tube Y.fam (CubeCat.wk M ≫ f) φ₂) (_ : HEq t₁ t₂)
        (b₁ b₂ : Y.fam.fiber (CubeCat.face0 M ≫ CubeCat.wk M ≫ f)) (_ : b₁ = b₂)
        h₁ h₂, HEq (Y.comp.comp (CubeCat.wk M ≫ f) φ₁ t₁ b₁ h₁) (Y.comp.comp (CubeCat.wk M ≫ f) φ₂ t₂ b₂ h₂) := by
      rintro _ _ rfl _ _ ht _ _ rfl _ _; cases eq_of_heq ht; rfl
    refine hcomp_heq _ _ hφ_eq _ _ ?_ _ _ rfl _ _
    have htube : ∀ (φ₁ φ₂ : Face M.dim) (_ : φ₁ = φ₂)
        (t₁ : Tube Y.fam (CubeCat.wk M ≫ f) φ₁) (t₂ : Tube Y.fam (CubeCat.wk M ≫ f) φ₂),
        (∀ {N} (ρ : N ⟶ CubeCat.prod M CubeCat.one)
          (h₁ : (Face.subst (CubeCat.wk M) φ₁).holds ρ)
          (h₂ : (Face.subst (CubeCat.wk M) φ₂).holds ρ),
          HEq (t₁.val ρ h₁) (t₂.val ρ h₂)) → HEq t₁ t₂ := by
      rintro _ _ rfl t₁ t₂ ht
      exact heq_of_eq (PartialElem.ext (fun ρ hρ => eq_of_heq (ht ρ hρ hρ)))
    refine htube _ _ hφ_eq _ _ ?_
    intro N ρ h₁ h₂
    dsimp only [Tube.pull]
    have haux : ∀ (ρ₁ ρ₂ : N ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
        (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
        (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
        HEq ((u.val ρ₁ h₁').val (𝟙 N) (ρ ≫ CubeCat.wk M ≫ f))
          ((u.val ρ₂ h₂').val (𝟙 N) (ρ ≫ CubeCat.wk M ≫ f)) := by
      rintro _ _ rfl _ _; rfl
    exact haux (ρ ≫ cubeLift (τ ≫ σ)) ((ρ ≫ cubeLift τ) ≫ cubeLift σ)
      (by rw [Category.assoc, cubeLift_comp']) _ _

/-- Fibrant pushforward `pushToZero Y : FibFam.{u} CubeCat.zero`. -/
def pushToZero {K : CubeCat} (Y : FibFam.{u} K) : FibFam.{u} CubeCat.zero where
  fam := pushToZeroFam Y.fam
  comp := pushToZeroComp Y

/-- Context-polymorphic non-dependent eliminator from `(fibReplFam X).pull (CubeCat.toZero K)`
    into ANY `Y : FibFam.{u} K` (any base `K`, any universe `u`). -/
def fibReplRecOverZero {K : CubeCat} (X : HSFam.{0} CubeCat.zero) (Y : FibFam.{u} K)
    (η : ∀ {J : CubeCat} (f : J ⟶ K), X.fiber (f ≫ CubeCat.toZero K) → Y.fam.fiber f)
    (hη : ∀ {L J : CubeCat} (σ : L ⟶ J) (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ (f ≫ CubeCat.toZero K) x))
    {J : CubeCat} (f : J ⟶ K) (a : (fibReplFam X).fam.fiber (f ≫ CubeCat.toZero K)) :
    Y.fam.fiber f :=
  let η' : ∀ {M : CubeCat} (g : M ⟶ CubeCat.zero), X.fiber g → (pushToZero Y).fam.fiber g :=
    fun {M} g x =>
      { val := fun {L} τ h =>
          η h (cast (congrArg X.fiber (cubeCat_toZero_eq _ _)) (X.restr τ g x))
        nat := fun {N L} σ τ h => by
          rw [hη σ h]
          congr 1
          apply eq_of_heq
          have hcast : ∀ (f₁ f₂ : L ⟶ CubeCat.zero) (hf : f₁ = f₂) (y : X.fiber f₁),
              HEq (X.restr σ f₂ (cast (congrArg X.fiber hf) y)) (X.restr σ f₁ y) := by
            rintro _ _ rfl _; rfl
          exact (hcast _ _ (cubeCat_toZero_eq _ _) _).trans
            ((heq_of_eq (X.restr_comp σ τ g x).symm).trans (cast_heq _ _).symm) }
  let hη' : ∀ {N M : CubeCat} (σ : N ⟶ M) (g : M ⟶ CubeCat.zero) (x : X.fiber g),
      (pushToZero Y).fam.restr σ g (η' g x) = η' (σ ≫ g) (X.restr σ g x) := by
    intro N M σ g x
    apply PushToZeroElem.ext; intro L τ h
    dsimp only [pushToZero, pushToZeroFam, η']
    congr 1
    apply eq_of_heq
    exact (cast_heq _ _).trans ((heq_of_eq (X.restr_comp τ σ g x)).trans (cast_heq _ _).symm)
  (fibReplRec X (pushToZero Y) η' hη' (f ≫ CubeCat.toZero K) a).val (𝟙 J) f

theorem fibReplRecOverZero_eta {K : CubeCat} (X : HSFam.{0} CubeCat.zero) (Y : FibFam.{u} K)
    (η : ∀ {J : CubeCat} (f : J ⟶ K), X.fiber (f ≫ CubeCat.toZero K) → Y.fam.fiber f)
    (hη : ∀ {L J : CubeCat} (σ : L ⟶ J) (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ (f ≫ CubeCat.toZero K) x))
    {J : CubeCat} (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)) :
    fibReplRecOverZero X Y η hη f (fibReplEta X (f ≫ CubeCat.toZero K) x) = η f x := by
  dsimp only [fibReplRecOverZero]
  rw [fibReplRec_eta]
  dsimp only
  congr 1
  apply eq_of_heq
  exact (cast_heq _ _).trans (heq_of_eq (X.restr_id (f ≫ CubeCat.toZero K) x))

theorem fibReplRecOverZero_restr {K L J : CubeCat} (X : HSFam.{0} CubeCat.zero) (Y : FibFam.{u} K)
    (η : ∀ {M : CubeCat} (f : M ⟶ K), X.fiber (f ≫ CubeCat.toZero K) → Y.fam.fiber f)
    (hη : ∀ {N M : CubeCat} (σ : N ⟶ M) (f : M ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      Y.fam.restr σ f (η f x) = η (σ ≫ f) (X.restr σ (f ≫ CubeCat.toZero K) x))
    (σ : L ⟶ J) (f : J ⟶ K) (a : (fibReplFam X).fam.fiber (f ≫ CubeCat.toZero K)) :
    Y.fam.restr σ f (fibReplRecOverZero X Y η hη f a) =
      fibReplRecOverZero X Y η hη (σ ≫ f) ((fibReplFam X).fam.restr σ (f ≫ CubeCat.toZero K) a) := by
  dsimp only [fibReplRecOverZero]
  rw [PushToZeroElem.nat]
  have hrec := fibReplRec_restr X (pushToZero Y)
    (fun {M} g x =>
      { val := fun {N} τ h =>
          η h (cast (congrArg X.fiber (cubeCat_toZero_eq _ _)) (X.restr τ g x))
        nat := fun {N' N} τ' τ h => by
          rw [hη τ' h]; congr 1; apply eq_of_heq
          have hcast : ∀ (f₁ f₂ : N ⟶ CubeCat.zero) (hf : f₁ = f₂) (y : X.fiber f₁),
              HEq (X.restr τ' f₂ (cast (congrArg X.fiber hf) y)) (X.restr τ' f₁ y) := by
            rintro _ _ rfl _; rfl
          exact (hcast _ _ (cubeCat_toZero_eq _ _) _).trans
            ((heq_of_eq (X.restr_comp τ' τ g x).symm).trans (cast_heq _ _).symm) })
    (fun {N M} τ g x => by
      apply PushToZeroElem.ext; intro N' τ' h
      dsimp only [pushToZero, pushToZeroFam]; congr 1; apply eq_of_heq
      exact (cast_heq _ _).trans ((heq_of_eq (X.restr_comp τ' τ g x)).trans (cast_heq _ _).symm))
    σ (f ≫ CubeCat.toZero K) a
  have h := congrArg (fun s : PushToZeroElem Y.fam L => s.val (𝟙 L) (σ ≫ f)) hrec
  dsimp only [pushToZero, pushToZeroFam] at h
  rw [Category.id_comp] at h
  rw [Category.comp_id]
  exact h

/-- Pullback functoriality of `fibReplRecOverZero` along any `σ : K' ⟶ K`. -/
theorem fibReplRecOverZero_pull {K' K : CubeCat} (σ : K' ⟶ K)
    (X : HSFam.{0} CubeCat.zero) (Y : FibFam.{u} K)
    (η₁ : ∀ {M : CubeCat} (f : M ⟶ K), X.fiber (f ≫ CubeCat.toZero K) → Y.fam.fiber f)
    (hη₁ : ∀ {N M : CubeCat} (τ : N ⟶ M) (f : M ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      Y.fam.restr τ f (η₁ f x) = η₁ (τ ≫ f) (X.restr τ (f ≫ CubeCat.toZero K) x))
    (η₂ : ∀ {M : CubeCat} (f : M ⟶ K'), X.fiber (f ≫ CubeCat.toZero K') → (Y.pull σ).fam.fiber f)
    (hη₂ : ∀ {N M : CubeCat} (τ : N ⟶ M) (f : M ⟶ K') (x : X.fiber (f ≫ CubeCat.toZero K')),
      (Y.pull σ).fam.restr τ f (η₂ f x) = η₂ (τ ≫ f) (X.restr τ (f ≫ CubeCat.toZero K') x))
    (hη_eq : ∀ {M : CubeCat} (f : M ⟶ K') (x : X.fiber (f ≫ CubeCat.toZero K')),
      η₁ (f ≫ σ) (cast (congrArg X.fiber (cubeCat_toZero_eq _ _)) x) = η₂ f x)
    {J : CubeCat} (f : J ⟶ K') (a : (fibReplFam X).fam.fiber (f ≫ CubeCat.toZero K')) :
    fibReplRecOverZero X Y η₁ hη₁ (f ≫ σ)
        (cast (congrArg (fibReplFam X).fam.fiber (cubeCat_toZero_eq _ _)) a) =
      fibReplRecOverZero X (Y.pull σ) η₂ hη₂ f a := by
  let m : ∀ {M : CubeCat} (g : M ⟶ CubeCat.zero),
      (pushToZero Y).fam.fiber g → (pushToZero (Y.pull σ)).fam.fiber g :=
    fun {_} _ s =>
      { val := fun {L} τ h => s.val τ (h ≫ σ)
        nat := fun {N L} τ' τ h => by
          have h1 := s.nat τ' τ (h ≫ σ)
          dsimp only [FibFam.pull, HSFam.pull]
          exact h1.trans (by
            have hc : ∀ (f₁ f₂ : N ⟶ K) (_ : f₁ = f₂), HEq (s.val (τ' ≫ τ) f₁) (s.val (τ' ≫ τ) f₂) := by
              rintro _ _ rfl; rfl
            exact eq_of_heq (hc (τ' ≫ h ≫ σ) ((τ' ≫ h) ≫ σ) (Category.assoc ..).symm)) }
  have hm_comp : ∀ {M : CubeCat} (g : CubeCat.prod M CubeCat.one ⟶ CubeCat.zero) (φ : Face M.dim)
      (u₁ : Tube (pushToZero Y).fam g φ) (b₁ : (pushToZero Y).fam.fiber (CubeCat.face0 M ≫ g)) (h₁)
      (u₂ : Tube (pushToZero (Y.pull σ)).fam g φ) (b₂ : (pushToZero (Y.pull σ)).fam.fiber (CubeCat.face0 M ≫ g)) (h₂),
      (∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod M CubeCat.one) (hτ), m (τ ≫ g) (u₁.val τ hτ) = u₂.val τ hτ) →
      m (CubeCat.face0 M ≫ g) b₁ = b₂ →
      m (CubeCat.face1 M ≫ g) ((pushToZero Y).comp.comp g φ u₁ b₁ h₁) =
        (pushToZero (Y.pull σ)).comp.comp g φ u₂ b₂ h₂ := by
    intro M g φ u₁ b₁ h₁ u₂ b₂ h₂ hu hb
    apply PushToZeroElem.ext; intro L τ h
    dsimp only [m, pushToZero, pushToZeroComp, FibFam.pull, CompStruct.pull]
    have hcomp_eq : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ K) (_ : g₁ = g₂)
        (t₁ : Tube Y.fam g₁ (Face.subst τ φ)) (t₂ : Tube Y.fam g₂ (Face.subst τ φ))
        (_ : ∀ {N : CubeCat} (ρ : N ⟶ CubeCat.prod L CubeCat.one) (hρ), HEq (t₁.val ρ hρ) (t₂.val ρ hρ))
        (c₁ : Y.fam.fiber (CubeCat.face0 L ≫ g₁)) (c₂ : Y.fam.fiber (CubeCat.face0 L ≫ g₂)) (_ : HEq c₁ c₂)
        ha₁ ha₂,
        HEq (Y.comp.comp g₁ (Face.subst τ φ) t₁ c₁ ha₁) (Y.comp.comp g₂ (Face.subst τ φ) t₂ c₂ ha₂) := by
      rintro _ _ rfl t₁ t₂ ht c₁ c₂ hc _ _
      have ht' : t₁ = t₂ := PartialElem.ext fun ρ hρ => eq_of_heq (ht ρ hρ)
      cases ht'; cases eq_of_heq hc; rfl
    apply eq_of_heq
    refine (cast_heq _ _).trans ((hcomp_eq (CubeCat.wk L ≫ h ≫ σ) ((CubeCat.wk L ≫ h) ≫ σ) (Category.assoc ..).symm
      _ _ (fun {N} ρ hρ => ?_) _ _ ?_ _ _).trans (cast_heq _ _).symm)
    · have hρ' : (Face.subst (CubeCat.wk M) φ).holds (ρ ≫ cubeLift τ) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
        rw [Face.holds_subst_iff, Face.holds_subst_iff] at hρ; exact hρ
      have hu' := congrArg (fun s : PushToZeroElem (Y.pull σ).fam N => s.val (𝟙 N) (ρ ≫ CubeCat.wk L ≫ h))
        (hu (ρ ≫ cubeLift τ) hρ')
      dsimp only [pushToZeroTube, m] at hu' ⊢
      have hc : ∀ (f₁ f₂ : N ⟶ K) (_ : f₁ = f₂),
          HEq ((u₁.val (ρ ≫ cubeLift τ) hρ').val (𝟙 N) f₁) ((u₁.val (ρ ≫ cubeLift τ) hρ').val (𝟙 N) f₂) := by
        rintro _ _ rfl; rfl
      exact (hc (ρ ≫ CubeCat.wk L ≫ h ≫ σ) ((ρ ≫ CubeCat.wk L ≫ h) ≫ σ) (by simp [Category.assoc])).trans
        (heq_of_eq hu')
    · have hb' := congrArg (fun s : PushToZeroElem (Y.pull σ).fam M => s.val τ h) hb
      dsimp only [m] at hb' ⊢
      exact (cast_heq _ _).trans ((heq_of_eq hb').trans (cast_heq _ _).symm)
  let η₁' : ∀ {M : CubeCat} (g : M ⟶ CubeCat.zero), X.fiber g → (pushToZero Y).fam.fiber g :=
    fun {M} g x =>
      { val := fun {L} τ h => η₁ h (cast (congrArg X.fiber (cubeCat_toZero_eq _ _)) (X.restr τ g x))
        nat := fun {N L} τ' τ h => by
          rw [hη₁ τ' h]; congr 1; apply eq_of_heq
          have hcast : ∀ (f₁ f₂ : L ⟶ CubeCat.zero) (hf : f₁ = f₂) (y : X.fiber f₁),
              HEq (X.restr τ' f₂ (cast (congrArg X.fiber hf) y)) (X.restr τ' f₁ y) := by
            rintro _ _ rfl _; rfl
          exact (hcast _ _ (cubeCat_toZero_eq _ _) _).trans
            ((heq_of_eq (X.restr_comp τ' τ g x).symm).trans (cast_heq _ _).symm) }
  let hη₁' : ∀ {N M : CubeCat} (τ : N ⟶ M) (g : M ⟶ CubeCat.zero) (x : X.fiber g),
      (pushToZero Y).fam.restr τ g (η₁' g x) = η₁' (τ ≫ g) (X.restr τ g x) := by
    intro N M τ g x; apply PushToZeroElem.ext; intro L τ' h
    dsimp only [pushToZero, pushToZeroFam, η₁']; congr 1; apply eq_of_heq
    exact (cast_heq _ _).trans ((heq_of_eq (X.restr_comp τ' τ g x)).trans (cast_heq _ _).symm)
  let η₂' : ∀ {M : CubeCat} (g : M ⟶ CubeCat.zero), X.fiber g → (pushToZero (Y.pull σ)).fam.fiber g :=
    fun {M} g x =>
      { val := fun {L} τ h => η₂ h (cast (congrArg X.fiber (cubeCat_toZero_eq _ _)) (X.restr τ g x))
        nat := fun {N L} τ' τ h => by
          rw [hη₂ τ' h]; congr 1; apply eq_of_heq
          have hcast : ∀ (f₁ f₂ : L ⟶ CubeCat.zero) (hf : f₁ = f₂) (y : X.fiber f₁),
              HEq (X.restr τ' f₂ (cast (congrArg X.fiber hf) y)) (X.restr τ' f₁ y) := by
            rintro _ _ rfl _; rfl
          exact (hcast _ _ (cubeCat_toZero_eq _ _) _).trans
            ((heq_of_eq (X.restr_comp τ' τ g x).symm).trans (cast_heq _ _).symm) }
  let hη₂' : ∀ {N M : CubeCat} (τ : N ⟶ M) (g : M ⟶ CubeCat.zero) (x : X.fiber g),
      (pushToZero (Y.pull σ)).fam.restr τ g (η₂' g x) = η₂' (τ ≫ g) (X.restr τ g x) := by
    intro N M τ g x; apply PushToZeroElem.ext; intro L τ' h
    dsimp only [pushToZero, pushToZeroFam, η₂']; congr 1; apply eq_of_heq
    exact (cast_heq _ _).trans ((heq_of_eq (X.restr_comp τ' τ g x)).trans (cast_heq _ _).symm)
  have hmap := fibReplRec_map X (pushToZero Y) (pushToZero (Y.pull σ)) η₁' hη₁' η₂' hη₂' m
    (fun {M} g x => by
      apply PushToZeroElem.ext; intro L τ h
      dsimp only [m, η₁', η₂']
      rw [← hη_eq h]
      congr 1; apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
    hm_comp (f ≫ CubeCat.toZero K') a
  have hval := congrArg (fun s : PushToZeroElem (Y.pull σ).fam J => s.val (𝟙 J) f) hmap
  dsimp only [fibReplRecOverZero, m] at hval ⊢
  refine (?_ : _ = _).trans hval
  have hc : ∀ (g₁ g₂ : J ⟶ CubeCat.zero) (_ : g₁ = g₂)
      (a₁ : (fibReplFam X).fam.fiber g₁) (a₂ : (fibReplFam X).fam.fiber g₂) (_ : HEq a₁ a₂),
      (fibReplRec X (pushToZero Y) η₁' hη₁' g₁ a₁).val (𝟙 J) (f ≫ σ) =
        (fibReplRec X (pushToZero Y) η₁' hη₁' g₂ a₂).val (𝟙 J) (f ≫ σ) := by
    rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
  exact hc _ _ (cubeCat_toZero_eq _ _) _ _ (cast_heq _ _)

/-! ## 2. Context-Polymorphic Dependent Elimination Over `CubeCat.zero` -/

/-- Dependent right-Kan pushforward element for `P : DepHSFam.{0} (A.pull (CubeCat.toZero K))`. -/
structure PushDepToZeroElem {K : CubeCat} {A : HSFam.{0} CubeCat.zero}
    (P : DepHSFam.{0} (A.pull (CubeCat.toZero K)))
    {J : CubeCat} (g : J ⟶ CubeCat.zero) (a : A.fiber g) : Type 0 where
  val : ∀ {L : CubeCat} (τ : L ⟶ J) (f : L ⟶ K),
    P.fiber f (cast (congrArg A.fiber (cubeCat_toZero_eq (τ ≫ g) (f ≫ CubeCat.toZero K))) (A.restr τ g a))
  nat : ∀ {M L : CubeCat} (h : M ⟶ L) (τ : L ⟶ J) (f : L ⟶ K),
    HEq (P.restr h f (val τ f)) (val (h ≫ τ) (h ≫ f))

theorem PushDepToZeroElem.ext {K J : CubeCat} {A : HSFam.{0} CubeCat.zero}
    {P : DepHSFam.{0} (A.pull (CubeCat.toZero K))} {g : J ⟶ CubeCat.zero} {a : A.fiber g}
    {s₁ s₂ : PushDepToZeroElem P g a}
    (h : ∀ {L : CubeCat} (τ : L ⟶ J) (f : L ⟶ K), s₁.val τ f = s₂.val τ f) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext L τ f; exact h τ f

/-- Dependent right-Kan pushforward `DepHSFam` over `A : HSFam.{0} CubeCat.zero`. -/
def pushDepToZeroFam {K : CubeCat} {A : HSFam.{0} CubeCat.zero}
    (P : DepHSFam.{0} (A.pull (CubeCat.toZero K))) : DepHSFam.{0} A where
  fiber g a := PushDepToZeroElem P g a
  restr {L J} σ g {a} s :=
    { val := fun {M} τ f =>
        cast (congrArg (P.fiber f) (by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq (A.restr_comp τ σ g a)).trans (cast_heq _ _).symm)))
          (s.val (τ ≫ σ) f)
      nat := fun {N M} h τ f => by
        have hcast : ∀ (a₁ a₂ : A.fiber (f ≫ CubeCat.toZero K)) (ha : a₁ = a₂) (b : P.fiber f a₁),
            HEq (P.restr h f (cast (congrArg (P.fiber f) ha) b)) (P.restr h f b) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq (A.restr_comp τ σ g a)).trans (cast_heq _ _).symm)) _).trans ?_
        refine (s.nat h (τ ≫ σ) f).trans ?_
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have haux : ∀ (ρ₁ ρ₂ : N ⟶ J) (_ : ρ₁ = ρ₂),
            HEq (s.val ρ₁ (h ≫ f)) (s.val ρ₂ (h ≫ f)) := by rintro _ _ rfl; rfl
        exact haux (h ≫ τ ≫ σ) ((h ≫ τ) ≫ σ) (Category.assoc ..).symm }
  restr_id {J} g a s := by
    have haux : ∀ (g₁ g₂ : J ⟶ CubeCat.zero) (_ : g₁ = g₂)
        (a₁ : A.fiber g₁) (a₂ : A.fiber g₂) (_ : HEq a₁ a₂)
        (s₁ : PushDepToZeroElem P g₁ a₁) (s₂ : PushDepToZeroElem P g₂ a₂),
        (∀ {L} (τ : L ⟶ J) (f : L ⟶ K), HEq (s₁.val τ f) (s₂.val τ f)) → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ ha s₁ s₂ h; cases eq_of_heq ha
      exact heq_of_eq (PushDepToZeroElem.ext (fun τ f => eq_of_heq (h τ f)))
    refine haux _ _ (Category.id_comp g) _ _ (heq_of_eq (A.restr_id g a)) _ _ ?_
    intro L τ f
    refine (cast_heq _ _).trans ?_
    have hcomp : ∀ (ρ₁ ρ₂ : L ⟶ J) (_ : ρ₁ = ρ₂), HEq (s.val ρ₁ f) (s.val ρ₂ f) := by
      rintro _ _ rfl; rfl
    exact hcomp (τ ≫ 𝟙 J) τ (Category.comp_id τ)
  restr_comp {M L J} h σ g a s := by
    have haux : ∀ (g₁ g₂ : M ⟶ CubeCat.zero) (_ : g₁ = g₂)
        (a₁ : A.fiber g₁) (a₂ : A.fiber g₂) (_ : HEq a₁ a₂)
        (s₁ : PushDepToZeroElem P g₁ a₁) (s₂ : PushDepToZeroElem P g₂ a₂),
        (∀ {N} (τ : N ⟶ M) (f : N ⟶ K), HEq (s₁.val τ f) (s₂.val τ f)) → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ ha s₁ s₂ h'; cases eq_of_heq ha
      exact heq_of_eq (PushDepToZeroElem.ext (fun τ f => eq_of_heq (h' τ f)))
    refine haux _ _ rfl _ _ (heq_of_eq (A.restr_comp h σ g a)) _ _ ?_
    intro N τ f
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
    have hcomp : ∀ (ρ₁ ρ₂ : N ⟶ J) (_ : ρ₁ = ρ₂), HEq (s.val ρ₁ f) (s.val ρ₂ f) := by
      rintro _ _ rfl; rfl
    exact hcomp (τ ≫ h ≫ σ) ((τ ≫ h) ≫ σ) (Category.assoc ..).symm

/-- Dependent Kan composition structure on `pushDepToZeroFam P.fam`. -/
def pushDepToZeroComp {K : CubeCat} {A : FibFam.{0} CubeCat.zero}
    (P : DepFibFam.{0} (A.pull (CubeCat.toZero K))) :
    DepCompStruct (pushDepToZeroFam P.fam) where
  comp {J} g a φ u b₀ hagree :=
    { val := fun {L} τ f =>
        let aL : A.fam.fiber ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) :=
          cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ _)) (A.fam.restr (cubeLift τ) g a)
        let dtL : DepTube P.fam (CubeCat.wk L ≫ f) aL (Face.subst τ φ) :=
          { val := fun {M} σ hσ =>
              cast (congrArg (P.fam.fiber (σ ≫ CubeCat.wk L ≫ f)) (by
                apply eq_of_heq
                dsimp only [FibFam.pull, HSFam.pull]
                refine (cast_heq _ _).trans ?_
                rw [A.fam.restr_id]
                refine (heq_of_eq (A.fam.restr_comp σ (cubeLift τ) g a)).trans ?_
                have hcast : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂)
                    (x : A.fam.fiber g₁),
                    HEq (A.fam.restr σ g₁ x) (A.fam.restr σ g₂ (cast (congrArg A.fam.fiber hg) x)) := by
                  rintro _ _ rfl _; rfl
                exact hcast _ _ (cubeCat_toZero_eq _ _) _))
                ((u.val (σ ≫ cubeLift τ) (by
                  rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
                  rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ)).val (𝟙 M) (σ ≫ CubeCat.wk L ≫ f))
            nat := fun {M' M} h σ hσ => by
              refine (?_ : HEq _ _).trans (cast_heq _ _).symm
              have hcast : ∀ (a₁ a₂ : A.fam.fiber ((σ ≫ CubeCat.wk L ≫ f) ≫ CubeCat.toZero K))
                  (ha : a₁ = a₂) (b : P.fam.fiber (σ ≫ CubeCat.wk L ≫ f) a₁),
                  HEq (P.fam.restr h (σ ≫ CubeCat.wk L ≫ f) (cast (congrArg (P.fam.fiber (σ ≫ CubeCat.wk L ≫ f)) ha) b))
                    (P.fam.restr h (σ ≫ CubeCat.wk L ≫ f) b) := by
                rintro _ _ rfl _; rfl
              refine (hcast _ _ (by
                apply eq_of_heq
                dsimp only [FibFam.pull, HSFam.pull]
                refine (cast_heq _ _).trans ?_
                rw [A.fam.restr_id]
                refine (heq_of_eq (A.fam.restr_comp σ (cubeLift τ) g a)).trans ?_
                have hcast' : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂)
                    (x : A.fam.fiber g₁),
                    HEq (A.fam.restr σ g₁ x) (A.fam.restr σ g₂ (cast (congrArg A.fam.fiber hg) x)) := by
                  rintro _ _ rfl _; rfl
                exact hcast' _ _ (cubeCat_toZero_eq _ _) _) _).trans ?_
              refine (PushDepToZeroElem.nat _ h (𝟙 M) (σ ≫ CubeCat.wk L ≫ f)).trans ?_
              have hστ : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ cubeLift τ) := by
                rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
                rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ
              have hu := u.nat h (σ ≫ cubeLift τ) hστ
              have hval : ∀ (g₁ g₂ : M' ⟶ CubeCat.zero) (_ : g₁ = g₂)
                  (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
                  (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
                  HEq s₁ s₂ → HEq (s₁.val (𝟙 M') (h ≫ σ ≫ CubeCat.wk L ≫ f))
                    (s₂.val (𝟙 M') (h ≫ σ ≫ CubeCat.wk L ≫ f)) := by
                rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
              have hu' := hval _ _ rfl _ _ (heq_of_eq (A.fam.restr_comp h (σ ≫ cubeLift τ) g a).symm) _ _ hu
              dsimp only [pushDepToZeroFam] at hu'
              refine (?_ : HEq _ _).trans ((cast_heq _ _).symm.trans hu')
              have hcomp : ∀ (ρ₁ ρ₂ : M' ⟶ M) (_ : ρ₁ = ρ₂),
                  HEq ((u.val (σ ≫ cubeLift τ) hστ).val ρ₁ (h ≫ σ ≫ CubeCat.wk L ≫ f))
                    ((u.val (σ ≫ cubeLift τ) hστ).val ρ₂ (h ≫ σ ≫ CubeCat.wk L ≫ f)) := by
                rintro _ _ rfl; rfl
              exact hcomp (h ≫ 𝟙 M) (𝟙 M' ≫ h) (by rw [Category.comp_id, Category.id_comp]) }
        have hf0 : f = CubeCat.face0 L ≫ CubeCat.wk L ≫ f := by
          rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]
        have hf1 : CubeCat.face1 L ≫ CubeCat.wk L ≫ f = f := by
          rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]
        have ha0 : HEq
            (cast (congrArg A.fam.fiber (cubeCat_toZero_eq (τ ≫ CubeCat.face0 J ≫ g) (f ≫ CubeCat.toZero K)))
              (A.fam.restr τ (CubeCat.face0 J ≫ g) (A.fam.restr (CubeCat.face0 J) g a)))
            (A.fam.restr (CubeCat.face0 L) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL) := by
          refine (cast_heq _ _).trans ?_
          refine (heq_of_eq (A.fam.restr_comp τ (CubeCat.face0 J) g a).symm).trans ?_
          refine (A.fam.restr_heq_of_eq (face0_cubeLift τ).symm g a).trans ?_
          refine (heq_of_eq (A.fam.restr_comp (CubeCat.face0 L) (cubeLift τ) g a)).trans ?_
          have hcast : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂)
              (x : A.fam.fiber g₁),
              HEq (A.fam.restr (CubeCat.face0 L) g₁ x)
                (A.fam.restr (CubeCat.face0 L) g₂ (cast (congrArg A.fam.fiber hg) x)) := by
            rintro _ _ rfl _; rfl
          exact hcast _ _ (cubeCat_toZero_eq _ _) _
        have hfib0 : P.fam.fiber f
              (cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ _))
                (A.fam.restr τ (CubeCat.face0 J ≫ g) (A.fam.restr (CubeCat.face0 J) g a))) =
            P.fam.fiber (CubeCat.face0 L ≫ CubeCat.wk L ≫ f)
              (A.fam.restr (CubeCat.face0 L) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL) := by
          have hgen : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
              (a₁ : A.fam.fiber (f₁ ≫ CubeCat.toZero K)) (a₂ : A.fam.fiber (f₂ ≫ CubeCat.toZero K)),
              HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
            rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
          exact hgen _ _ hf0 _ _ ha0
        let b₀L : P.fam.fiber (CubeCat.face0 L ≫ CubeCat.wk L ≫ f)
            (A.fam.restr (CubeCat.face0 L) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL) :=
          cast hfib0 (b₀.val τ f)
        have hdep_agree : ∀ {M : CubeCat} (σ : M ⟶ L) (hσ : (Face.subst τ φ).holds σ),
            HEq (P.fam.restr σ (CubeCat.face0 L ≫ CubeCat.wk L ≫ f) b₀L) (dtL.at0 σ hσ) := by
          intro M σ hσ
          dsimp only [b₀L, dtL, DepTube.at0]
          refine (?_ : HEq _ _).trans (cast_heq _ _).symm
          have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
              (a₁ : A.fam.fiber (f₁ ≫ CubeCat.toZero K)) (a₂ : A.fam.fiber (f₂ ≫ CubeCat.toZero K))
              (ha : HEq a₁ a₂) (b : P.fam.fiber f₁ a₁),
              HEq (P.fam.restr σ f₂ (cast (by subst hf; cases eq_of_heq ha; rfl : P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂) b))
                (P.fam.restr σ f₁ b) := by
            rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
          refine (hcast _ _ hf0 _ _ ha0 _).trans ?_
          refine (b₀.nat σ τ f).trans ?_
          have hσ' : φ.holds (σ ≫ τ) := by rw [Face.holds_subst_iff] at hσ; exact hσ
          have hag := hagree (σ ≫ τ) hσ'
          have hval : ∀ (g₁ g₂ : M ⟶ CubeCat.zero) (_ : g₁ = g₂)
              (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
              (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
              HEq s₁ s₂ → HEq (s₁.val (𝟙 M) (σ ≫ f)) (s₂.val (𝟙 M) (σ ≫ f)) := by
            rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
          have hag' := hval _ _ rfl _ _ (heq_of_eq (A.fam.restr_comp (σ ≫ τ) (CubeCat.face0 J) g a).symm) _ _ hag
          dsimp only [pushDepToZeroFam, DepTube.at0] at hag'
          have hb0_eq : HEq (b₀.val (σ ≫ τ) (σ ≫ f)) (b₀.val (𝟙 M ≫ σ ≫ τ) (σ ≫ f)) := by
            have hcomp : ∀ (ρ₁ ρ₂ : M ⟶ J) (_ : ρ₁ = ρ₂),
                HEq (b₀.val ρ₁ (σ ≫ f)) (b₀.val ρ₂ (σ ≫ f)) := by rintro _ _ rfl; rfl
            exact hcomp (σ ≫ τ) (𝟙 M ≫ σ ≫ τ) (Category.id_comp _).symm
          refine (hb0_eq.trans ((cast_heq _ _).symm.trans hag')).trans ?_
          have haux : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
              (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
              (f₁ f₂ : M ⟶ K) (_ : f₁ = f₂),
              HEq ((u.val ρ₁ h₁).val (𝟙 M) f₁) ((u.val ρ₂ h₂).val (𝟙 M) f₂) := by
            rintro _ _ rfl _ _ _ _ rfl; rfl
          exact haux ((σ ≫ τ) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 L) ≫ cubeLift τ)
            (by rw [Category.assoc, ← face0_cubeLift, Category.assoc]) _ _
            (σ ≫ f) ((σ ≫ CubeCat.face0 L) ≫ CubeCat.wk L ≫ f)
            (by rw [Category.assoc, ← Category.assoc (f := CubeCat.face0 L), CubeCat.face0_wk, Category.id_comp])
        have ha1 : HEq
            (A.fam.restr (CubeCat.face1 L) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL)
            (cast (congrArg A.fam.fiber (cubeCat_toZero_eq (τ ≫ CubeCat.face1 J ≫ g) (f ≫ CubeCat.toZero K)))
              (A.fam.restr τ (CubeCat.face1 J ≫ g) (A.fam.restr (CubeCat.face1 J) g a))) := by
          have hcast : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂)
              (x : A.fam.fiber g₁),
              HEq (A.fam.restr (CubeCat.face1 L) g₂ (cast (congrArg A.fam.fiber hg) x))
                (A.fam.restr (CubeCat.face1 L) g₁ x) := by
            rintro _ _ rfl _; rfl
          refine (hcast _ _ (cubeCat_toZero_eq _ _) _).trans ?_
          refine (heq_of_eq (A.fam.restr_comp (CubeCat.face1 L) (cubeLift τ) g a).symm).trans ?_
          refine (A.fam.restr_heq_of_eq (face1_cubeLift τ) g a).trans ?_
          exact (heq_of_eq (A.fam.restr_comp τ (CubeCat.face1 J) g a)).trans (cast_heq _ _).symm
        have hfib1 : P.fam.fiber (CubeCat.face1 L ≫ CubeCat.wk L ≫ f)
              (A.fam.restr (CubeCat.face1 L) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL) =
            P.fam.fiber f
              (cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ _))
                (A.fam.restr τ (CubeCat.face1 J ≫ g) (A.fam.restr (CubeCat.face1 J) g a))) := by
          have hgen : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
              (a₁ : A.fam.fiber (f₁ ≫ CubeCat.toZero K)) (a₂ : A.fam.fiber (f₂ ≫ CubeCat.toZero K)),
              HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
            rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
          exact hgen _ _ hf1 _ _ ha1
        cast hfib1 (P.comp.comp (CubeCat.wk L ≫ f) aL (Face.subst τ φ) dtL b₀L hdep_agree)
      nat := fun {M L} h τ f => by
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
            (a₁ : A.fam.fiber (f₁ ≫ CubeCat.toZero K)) (a₂ : A.fam.fiber (f₂ ≫ CubeCat.toZero K))
            (ha : HEq a₁ a₂) (b : P.fam.fiber f₁ a₁),
            HEq (P.fam.restr h f₂ (cast (by subst hf; cases eq_of_heq ha; rfl : P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂) b))
              (P.fam.restr h f₁ b) := by
          rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
        have hf1 : CubeCat.face1 L ≫ CubeCat.wk L ≫ f = f := by
          rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]
        have hf0 : f = CubeCat.face0 L ≫ CubeCat.wk L ≫ f := by
          rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]
        have hf0M : h ≫ f = CubeCat.face0 M ≫ CubeCat.wk M ≫ h ≫ f := by
          rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]
        let aL : A.fam.fiber ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) :=
          cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ _)) (A.fam.restr (cubeLift τ) g a)
        let aM : A.fam.fiber ((CubeCat.wk M ≫ h ≫ f) ≫ CubeCat.toZero K) :=
          cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ _)) (A.fam.restr (cubeLift (h ≫ τ)) g a)
        have ha1 : HEq
            (A.fam.restr (CubeCat.face1 L) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL)
            (cast (congrArg A.fam.fiber (cubeCat_toZero_eq (τ ≫ CubeCat.face1 J ≫ g) (f ≫ CubeCat.toZero K)))
              (A.fam.restr τ (CubeCat.face1 J ≫ g) (A.fam.restr (CubeCat.face1 J) g a))) := by
          have hc : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂) (x : A.fam.fiber g₁),
              HEq (A.fam.restr (CubeCat.face1 L) g₂ (cast (congrArg A.fam.fiber hg) x))
                (A.fam.restr (CubeCat.face1 L) g₁ x) := by rintro _ _ rfl _; rfl
          refine (hc _ _ (cubeCat_toZero_eq _ _) _).trans ?_
          refine (heq_of_eq (A.fam.restr_comp (CubeCat.face1 L) (cubeLift τ) g a).symm).trans ?_
          refine (A.fam.restr_heq_of_eq (face1_cubeLift τ) g a).trans ?_
          exact (heq_of_eq (A.fam.restr_comp τ (CubeCat.face1 J) g a)).trans (cast_heq _ _).symm
        refine (hcast _ _ hf1 _ _ ha1 _).trans ?_
        have hg_eq : cubeLift h ≫ CubeCat.wk L ≫ f = CubeCat.wk M ≫ h ≫ f := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        have ha_heq : HEq (A.fam.restr (cubeLift h) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL) aM := by
          have hc : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂) (x : A.fam.fiber g₁),
              HEq (A.fam.restr (cubeLift h) g₂ (cast (congrArg A.fam.fiber hg) x))
                (A.fam.restr (cubeLift h) g₁ x) := by rintro _ _ rfl _; rfl
          refine (hc _ _ (cubeCat_toZero_eq _ _) _).trans ?_
          refine (heq_of_eq (A.fam.restr_comp (cubeLift h) (cubeLift τ) g a).symm).trans ?_
          exact (A.fam.restr_heq_of_eq (cubeLift_comp' h τ) g a).trans (cast_heq _ _).symm
        have hφ_eq : Face.subst h (Face.subst τ φ) = Face.subst (h ≫ τ) φ := by
          ext ρ; exact congrArg φ.1 (funext fun i => (K3.eval_subst h (τ i) ρ).symm)
        have ha0M : HEq
            (cast (congrArg A.fam.fiber (cubeCat_toZero_eq ((h ≫ τ) ≫ CubeCat.face0 J ≫ g) ((h ≫ f) ≫ CubeCat.toZero K)))
              (A.fam.restr (h ≫ τ) (CubeCat.face0 J ≫ g) (A.fam.restr (CubeCat.face0 J) g a)))
            (A.fam.restr (CubeCat.face0 M) ((CubeCat.wk M ≫ h ≫ f) ≫ CubeCat.toZero K) aM) := by
          refine (cast_heq _ _).trans ?_
          refine (heq_of_eq (A.fam.restr_comp (h ≫ τ) (CubeCat.face0 J) g a).symm).trans ?_
          refine (A.fam.restr_heq_of_eq (face0_cubeLift (h ≫ τ)).symm g a).trans ?_
          refine (heq_of_eq (A.fam.restr_comp (CubeCat.face0 M) (cubeLift (h ≫ τ)) g a)).trans ?_
          have hc : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂) (x : A.fam.fiber g₁),
              HEq (A.fam.restr (CubeCat.face0 M) g₁ x)
                (A.fam.restr (CubeCat.face0 M) g₂ (cast (congrArg A.fam.fiber hg) x)) := by rintro _ _ rfl _; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _) _
        have hfib0M : P.fam.fiber (h ≫ f)
              (cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ _))
                (A.fam.restr (h ≫ τ) (CubeCat.face0 J ≫ g) (A.fam.restr (CubeCat.face0 J) g a))) =
            P.fam.fiber (CubeCat.face0 M ≫ CubeCat.wk M ≫ h ≫ f)
              (A.fam.restr (CubeCat.face0 M) ((CubeCat.wk M ≫ h ≫ f) ≫ CubeCat.toZero K) aM) := by
          have hgen : ∀ (f₁ f₂ : M ⟶ K) (hf : f₁ = f₂)
              (a₁ : A.fam.fiber (f₁ ≫ CubeCat.toZero K)) (a₂ : A.fam.fiber (f₂ ≫ CubeCat.toZero K)),
              HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
            rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
          exact hgen _ _ hf0M _ _ ha0M
        let b₀M : P.fam.fiber (CubeCat.face0 M ≫ CubeCat.wk M ≫ h ≫ f)
            (A.fam.restr (CubeCat.face0 M) ((CubeCat.wk M ≫ h ≫ f) ≫ CubeCat.toZero K) aM) :=
          cast hfib0M (b₀.val (h ≫ τ) (h ≫ f))
        have hfib_b0' : P.fam.fiber (CubeCat.face0 M ≫ CubeCat.wk M ≫ h ≫ f)
              (A.fam.restr (CubeCat.face0 M) ((CubeCat.wk M ≫ h ≫ f) ≫ CubeCat.toZero K) aM) =
            P.fam.fiber (CubeCat.face0 M ≫ cubeLift h ≫ CubeCat.wk L ≫ f)
              (A.fam.restr (CubeCat.face0 M) ((cubeLift h ≫ CubeCat.wk L ≫ f) ≫ CubeCat.toZero K)
                (A.fam.restr (cubeLift h) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL)) := by
          have hgen : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ K) (_ : g₁ = g₂)
              (x₁ : A.fam.fiber (g₁ ≫ CubeCat.toZero K)) (x₂ : A.fam.fiber (g₂ ≫ CubeCat.toZero K)),
              HEq x₁ x₂ →
              P.fam.fiber (CubeCat.face0 M ≫ g₁) (A.fam.restr (CubeCat.face0 M) (g₁ ≫ CubeCat.toZero K) x₁) =
                P.fam.fiber (CubeCat.face0 M ≫ g₂) (A.fam.restr (CubeCat.face0 M) (g₂ ≫ CubeCat.toZero K) x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact hgen _ _ hg_eq.symm _ _ ha_heq.symm
        let b₀' := cast hfib_b0' b₀M
        have ha0L : HEq
            (cast (congrArg A.fam.fiber (cubeCat_toZero_eq (τ ≫ CubeCat.face0 J ≫ g) (f ≫ CubeCat.toZero K)))
              (A.fam.restr τ (CubeCat.face0 J ≫ g) (A.fam.restr (CubeCat.face0 J) g a)))
            (A.fam.restr (CubeCat.face0 L) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL) := by
          refine (cast_heq _ _).trans ?_
          refine (heq_of_eq (A.fam.restr_comp τ (CubeCat.face0 J) g a).symm).trans ?_
          refine (A.fam.restr_heq_of_eq (face0_cubeLift τ).symm g a).trans ?_
          refine (heq_of_eq (A.fam.restr_comp (CubeCat.face0 L) (cubeLift τ) g a)).trans ?_
          have hc : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂) (x : A.fam.fiber g₁),
              HEq (A.fam.restr (CubeCat.face0 L) g₁ x)
                (A.fam.restr (CubeCat.face0 L) g₂ (cast (congrArg A.fam.fiber hg) x)) := by rintro _ _ rfl _; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _) _
        have hb₀' : HEq b₀' (P.fam.restr h (CubeCat.face0 L ≫ CubeCat.wk L ≫ f)
            (cast (by
              have hgen : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
                  (a₁ : A.fam.fiber (f₁ ≫ CubeCat.toZero K)) (a₂ : A.fam.fiber (f₂ ≫ CubeCat.toZero K)),
                  HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
                rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
              exact hgen _ _ hf0 _ _ ha0L) (b₀.val τ f))) := by
          dsimp only [b₀', b₀M]
          refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
          exact (b₀.nat h τ f).symm.trans (hcast _ _ hf0 _ _ ha0L _).symm
        let dtL : DepTube P.fam (CubeCat.wk L ≫ f) aL (Face.subst τ φ) :=
          { val := fun {N} σ hσ =>
              cast (congrArg (P.fam.fiber (σ ≫ CubeCat.wk L ≫ f)) (by
                apply eq_of_heq
                dsimp only [FibFam.pull, HSFam.pull]
                refine (cast_heq _ _).trans ?_
                rw [A.fam.restr_id]
                refine (heq_of_eq (A.fam.restr_comp σ (cubeLift τ) g a)).trans ?_
                have hcast' : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂)
                    (x : A.fam.fiber g₁),
                    HEq (A.fam.restr σ g₁ x) (A.fam.restr σ g₂ (cast (congrArg A.fam.fiber hg) x)) := by
                  rintro _ _ rfl _; rfl
                exact hcast' _ _ (cubeCat_toZero_eq _ _) _))
                ((u.val (σ ≫ cubeLift τ) (by
                  rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
                  rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ)).val (𝟙 N) (σ ≫ CubeCat.wk L ≫ f))
            nat := fun {N' N} h' σ hσ => by
              refine (?_ : HEq _ _).trans (cast_heq _ _).symm
              have hcast' : ∀ (a₁ a₂ : A.fam.fiber ((σ ≫ CubeCat.wk L ≫ f) ≫ CubeCat.toZero K))
                  (ha : a₁ = a₂) (b : P.fam.fiber (σ ≫ CubeCat.wk L ≫ f) a₁),
                  HEq (P.fam.restr h' (σ ≫ CubeCat.wk L ≫ f) (cast (congrArg (P.fam.fiber (σ ≫ CubeCat.wk L ≫ f)) ha) b))
                    (P.fam.restr h' (σ ≫ CubeCat.wk L ≫ f) b) := by
                rintro _ _ rfl _; rfl
              refine (hcast' _ _ (by
                apply eq_of_heq
                dsimp only [FibFam.pull, HSFam.pull]
                refine (cast_heq _ _).trans ?_
                rw [A.fam.restr_id]
                refine (heq_of_eq (A.fam.restr_comp σ (cubeLift τ) g a)).trans ?_
                have hcast'' : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (hg : g₁ = g₂)
                    (x : A.fam.fiber g₁),
                    HEq (A.fam.restr σ g₁ x) (A.fam.restr σ g₂ (cast (congrArg A.fam.fiber hg) x)) := by
                  rintro _ _ rfl _; rfl
                exact hcast'' _ _ (cubeCat_toZero_eq _ _) _) _).trans ?_
              refine (PushDepToZeroElem.nat _ h' (𝟙 N) (σ ≫ CubeCat.wk L ≫ f)).trans ?_
              have hστ : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ cubeLift τ) := by
                rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
                rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ
              have hu := u.nat h' (σ ≫ cubeLift τ) hστ
              have hval : ∀ (g₁ g₂ : N' ⟶ CubeCat.zero) (_ : g₁ = g₂)
                  (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
                  (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
                  HEq s₁ s₂ → HEq (s₁.val (𝟙 N') (h' ≫ σ ≫ CubeCat.wk L ≫ f))
                    (s₂.val (𝟙 N') (h' ≫ σ ≫ CubeCat.wk L ≫ f)) := by
                rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
              have hu' := hval _ _ rfl _ _ (heq_of_eq (A.fam.restr_comp h' (σ ≫ cubeLift τ) g a).symm) _ _ hu
              dsimp only [pushDepToZeroFam] at hu'
              refine (?_ : HEq _ _).trans ((cast_heq _ _).symm.trans hu')
              have hcomp : ∀ (ρ₁ ρ₂ : N' ⟶ N) (_ : ρ₁ = ρ₂),
                  HEq ((u.val (σ ≫ cubeLift τ) hστ).val ρ₁ (h' ≫ σ ≫ CubeCat.wk L ≫ f))
                    ((u.val (σ ≫ cubeLift τ) hστ).val ρ₂ (h' ≫ σ ≫ CubeCat.wk L ≫ f)) := by
                rintro _ _ rfl; rfl
              exact hcomp (h' ≫ 𝟙 N) (𝟙 N' ≫ h') (by rw [Category.comp_id, Category.id_comp]) }
        have hagree' : ∀ {N : CubeCat} (σ : N ⟶ M) (hσ : (Face.subst h (Face.subst τ φ)).holds σ),
            HEq (P.fam.restr σ (CubeCat.face0 M ≫ cubeLift h ≫ CubeCat.wk L ≫ f) b₀') ((dtL.pull h).at0 σ hσ) := by
          intro N σ hσ
          refine (?_ : HEq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm
          have hcast2 : ∀ (f₁ f₂ : M ⟶ K) (hf : f₁ = f₂)
              (a₁ : A.fam.fiber (f₁ ≫ CubeCat.toZero K)) (a₂ : A.fam.fiber (f₂ ≫ CubeCat.toZero K))
              (ha : HEq a₁ a₂) (b : P.fam.fiber f₁ a₁),
              HEq (P.fam.restr σ f₂ (cast (by subst hf; cases eq_of_heq ha; rfl : P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂) b))
                (P.fam.restr σ f₁ b) := by
            rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
          have hfa : HEq (A.fam.restr (CubeCat.face0 M) ((CubeCat.wk M ≫ h ≫ f) ≫ CubeCat.toZero K) aM)
              (A.fam.restr (CubeCat.face0 M) ((cubeLift h ≫ CubeCat.wk L ≫ f) ≫ CubeCat.toZero K)
                (A.fam.restr (cubeLift h) ((CubeCat.wk L ≫ f) ≫ CubeCat.toZero K) aL)) := by
            have hgen : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ K) (_ : g₁ = g₂)
                (x₁ : A.fam.fiber (g₁ ≫ CubeCat.toZero K)) (x₂ : A.fam.fiber (g₂ ≫ CubeCat.toZero K)),
                HEq x₁ x₂ →
                HEq (A.fam.restr (CubeCat.face0 M) (g₁ ≫ CubeCat.toZero K) x₁)
                  (A.fam.restr (CubeCat.face0 M) (g₂ ≫ CubeCat.toZero K) x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact hgen _ _ hg_eq.symm _ _ ha_heq.symm
          refine (hcast2 _ _ (by rw [hg_eq]) _ _ hfa _).trans ?_
          dsimp only [b₀M]
          refine (hcast2 _ _ hf0M _ _ ha0M _).trans ?_
          refine (b₀.nat σ (h ≫ τ) (h ≫ f)).trans ?_
          have hσ' : φ.holds (σ ≫ h ≫ τ) := by
            rw [Face.holds_subst_iff, Face.holds_subst_iff, Category.assoc] at hσ; exact hσ
          have hag := hagree (σ ≫ h ≫ τ) hσ'
          have hval : ∀ (g₁ g₂ : N ⟶ CubeCat.zero) (_ : g₁ = g₂)
              (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
              (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
              HEq s₁ s₂ → HEq (s₁.val (𝟙 N) (σ ≫ h ≫ f)) (s₂.val (𝟙 N) (σ ≫ h ≫ f)) := by
            rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
          have hag' := hval _ _ rfl _ _ (heq_of_eq (A.fam.restr_comp (σ ≫ h ≫ τ) (CubeCat.face0 J) g a).symm) _ _ hag
          dsimp only [pushDepToZeroFam, DepTube.at0] at hag'
          have hb0_eq : HEq (b₀.val (σ ≫ h ≫ τ) (σ ≫ h ≫ f)) (b₀.val (𝟙 N ≫ σ ≫ h ≫ τ) (σ ≫ h ≫ f)) := by
            have hcomp : ∀ (ρ₁ ρ₂ : N ⟶ J) (_ : ρ₁ = ρ₂),
                HEq (b₀.val ρ₁ (σ ≫ h ≫ f)) (b₀.val ρ₂ (σ ≫ h ≫ f)) := by rintro _ _ rfl; rfl
            exact hcomp (σ ≫ h ≫ τ) (𝟙 N ≫ σ ≫ h ≫ τ) (Category.id_comp _).symm
          refine (hb0_eq.trans ((cast_heq _ _).symm.trans hag')).trans ?_
          have haux : ∀ (ρ₁ ρ₂ : N ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
              (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
              (f₁ f₂ : N ⟶ K) (_ : f₁ = f₂),
              HEq ((u.val ρ₁ h₁).val (𝟙 N) f₁) ((u.val ρ₂ h₂).val (𝟙 N) f₂) := by
            rintro _ _ rfl _ _ _ _ rfl; rfl
          exact haux ((σ ≫ h ≫ τ) ≫ CubeCat.face0 J) (((σ ≫ CubeCat.face0 M) ≫ cubeLift h) ≫ cubeLift τ)
            (by simp only [Category.assoc, face0_cubeLift]) _ _ _ _
            (by simp only [Category.assoc, ← Category.assoc (f := CubeCat.face0 M), CubeCat.face0_wk, Category.id_comp,
              ← Category.assoc (f := cubeLift h), cubeLift_wk])
        refine (P.comp.comp_natural h (CubeCat.wk L ≫ f) aL (Face.subst τ φ) dtL _ _ b₀' hb₀' hagree').trans ?_
        refine depComp_heq hg_eq ha_heq hφ_eq ?_ (cast_heq _ _)
        refine depTube_heq hg_eq ha_heq hφ_eq ?_
        intro N σ h₁ h₂
        dsimp only [DepTube.pull]
        refine ((cast_heq _ _).trans ((cast_heq _ _).trans (?_ : HEq _ _))).trans (cast_heq _ _).symm
        have haux : ∀ (ρ₁ ρ₂ : N ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
            (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
            (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
            (f₁ f₂ : N ⟶ K) (_ : f₁ = f₂),
            HEq ((u.val ρ₁ h₁').val (𝟙 N) f₁) ((u.val ρ₂ h₂').val (𝟙 N) f₂) := by
          rintro _ _ rfl _ _ _ _ rfl; rfl
        exact haux ((σ ≫ cubeLift h) ≫ cubeLift τ) (σ ≫ cubeLift (h ≫ τ))
          (by rw [Category.assoc, cubeLift_comp']) _ _ _ _
          (by rw [Category.assoc, ← Category.assoc (f := cubeLift h), cubeLift_wk, Category.assoc]) }
  comp_face {J} g a φ u b₀ hagree {L} σ hσ := by
    have haux : ∀ (g₁ g₂ : L ⟶ CubeCat.zero) (_ : g₁ = g₂)
        (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
        (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
        (∀ {M} (τ : M ⟶ L) (f : M ⟶ K), HEq (s₁.val τ f) (s₂.val τ f)) → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ ha s₁ s₂ h; cases eq_of_heq ha
      exact heq_of_eq (PushDepToZeroElem.ext (fun τ f => eq_of_heq (h τ f)))
    refine haux _ _ rfl _ _ (heq_of_eq (A.fam.restr_comp σ (CubeCat.face1 J) g a).symm) _ _ ?_
    intro M τ f
    dsimp only [pushDepToZeroFam, DepTube.at1]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    have hτ' : (Face.subst (τ ≫ σ) φ).holds (𝟙 M) := by
      rw [Face.holds_subst_iff, Category.id_comp]
      exact Face.holds_comp τ hσ
    refine (P.fam.restr_id _ _ _).symm.trans ((P.comp.comp_face (CubeCat.wk M ≫ f) _ (Face.subst (τ ≫ σ) φ) _ _ _ (𝟙 M) hτ').trans ?_)
    dsimp only [DepTube.at1]
    refine (cast_heq _ _).trans ?_
    have hρ : (𝟙 M ≫ CubeCat.face1 M) ≫ cubeLift (τ ≫ σ) = τ ≫ (σ ≫ CubeCat.face1 J) := by
      rw [Category.id_comp, face1_cubeLift, Category.assoc]
    have hf' : (𝟙 M ≫ CubeCat.face1 M) ≫ CubeCat.wk M ≫ f = f := by
      rw [Category.id_comp, ← Category.assoc, CubeCat.face1_wk, Category.id_comp]
    have haux2 : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
        (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
        (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
        (f₁ f₂ : M ⟶ K) (_ : f₁ = f₂),
        HEq ((u.val ρ₁ h₁).val (𝟙 M) f₁) ((u.val ρ₂ h₂).val (𝟙 M) f₂) := by
      rintro _ _ rfl _ _ _ _ rfl; rfl
    have hσ_f1 : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ CubeCat.face1 J) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ
    refine (haux2 _ _ hρ _ (Face.holds_comp τ hσ_f1) _ _ hf').trans ?_
    have hu := u.nat τ (σ ≫ CubeCat.face1 J) hσ_f1
    have hval : ∀ (g₁ g₂ : M ⟶ CubeCat.zero) (_ : g₁ = g₂)
        (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
        (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
        HEq s₁ s₂ → HEq (s₁.val (𝟙 M) f) (s₂.val (𝟙 M) f) := by
      rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
    have hu' := hval _ _ rfl _ _ (heq_of_eq (A.fam.restr_comp τ (σ ≫ CubeCat.face1 J) g a)) _ _ hu.symm
    dsimp only [pushDepToZeroFam] at hu'
    refine hu'.trans ((cast_heq _ _).trans ?_)
    have hcomp : ∀ (ρ₁ ρ₂ : M ⟶ L) (_ : ρ₁ = ρ₂),
        HEq ((u.val (σ ≫ CubeCat.face1 J) hσ_f1).val ρ₁ f) ((u.val (σ ≫ CubeCat.face1 J) hσ_f1).val ρ₂ f) := by
      rintro _ _ rfl; rfl
    exact hcomp (𝟙 M ≫ τ) τ (Category.id_comp τ)
  comp_natural {L J} σ g a φ u b₀ hagree b₀' hb₀' hagree' := by
    have haux : ∀ (g₁ g₂ : L ⟶ CubeCat.zero) (_ : g₁ = g₂)
        (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
        (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
        (∀ {M} (τ : M ⟶ L) (f : M ⟶ K), HEq (s₁.val τ f) (s₂.val τ f)) → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ ha s₁ s₂ h; cases eq_of_heq ha
      exact heq_of_eq (PushDepToZeroElem.ext (fun τ f => eq_of_heq (h τ f)))
    have ha1_heq : HEq (A.fam.restr σ (CubeCat.face1 J ≫ g) (A.fam.restr (CubeCat.face1 J) g a))
        (A.fam.restr (CubeCat.face1 L) (cubeLift σ ≫ g) (A.fam.restr (cubeLift σ) g a)) := by
      refine (heq_of_eq (A.fam.restr_comp σ (CubeCat.face1 J) g a).symm).trans ?_
      exact (A.fam.restr_heq_of_eq (face1_cubeLift σ).symm g a).trans
        (heq_of_eq (A.fam.restr_comp (CubeCat.face1 L) (cubeLift σ) g a))
    refine haux _ _ (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc]) _ _ ha1_heq _ _ ?_
    intro M τ f
    dsimp only [pushDepToZeroFam]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
    have ha_eq : (cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ ((CubeCat.wk M ≫ f) ≫ CubeCat.toZero K)))
          (A.fam.restr (cubeLift (τ ≫ σ)) g a) : (A.pull (CubeCat.toZero K)).fam.fiber (CubeCat.wk M ≫ f)) =
        cast (congrArg A.fam.fiber (cubeCat_toZero_eq _ ((CubeCat.wk M ≫ f) ≫ CubeCat.toZero K)))
          (A.fam.restr (cubeLift τ) (cubeLift σ ≫ g) (A.fam.restr (cubeLift σ) g a)) := by
      apply eq_of_heq
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      exact (A.fam.restr_heq_of_eq (cubeLift_comp' τ σ).symm g a).trans
        (heq_of_eq (A.fam.restr_comp (cubeLift τ) (cubeLift σ) g a))
    have hφ_eq : Face.subst (τ ≫ σ) φ = Face.subst τ (Face.subst σ φ) := by
      ext ρ; exact congrArg φ.1 (funext fun i => K3.eval_subst τ (σ i) ρ)
    refine depComp_heq rfl (heq_of_eq ha_eq) hφ_eq ?_ ?_
    · refine depTube_heq rfl (heq_of_eq ha_eq) hφ_eq ?_
      intro N ρ h₁ h₂
      dsimp only [DepTube.pull]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hval_u : ∀ (g₁ g₂ : N ⟶ CubeCat.zero) (_ : g₁ = g₂)
          (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
          (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
          HEq s₁ s₂ → HEq (s₁.val (𝟙 N) (ρ ≫ CubeCat.wk M ≫ f)) (s₂.val (𝟙 N) (ρ ≫ CubeCat.wk M ≫ f)) := by
        rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
      refine (?_ : HEq _ _).trans (hval_u _ _ (Category.assoc ..) _ _
        (heq_of_eq (A.fam.restr_comp (ρ ≫ cubeLift τ) (cubeLift σ) g a)) _ _ (cast_heq _ _).symm)
      have haux2 : ∀ (ρ₁ ρ₂ : N ⟶ CubeCat.prod J CubeCat.one) (_ : ρ₁ = ρ₂)
          (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁)
          (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
          HEq ((u.val ρ₁ h₁').val (𝟙 N) (ρ ≫ CubeCat.wk M ≫ f))
            ((u.val ρ₂ h₂').val (𝟙 N) (ρ ≫ CubeCat.wk M ≫ f)) := by
        rintro _ _ rfl _ _; rfl
      exact haux2 (ρ ≫ cubeLift (τ ≫ σ)) ((ρ ≫ cubeLift τ) ≫ cubeLift σ)
        (by rw [Category.assoc, cubeLift_comp']) _ _
    · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have ha0_heq : HEq (A.fam.restr (CubeCat.face0 L) (cubeLift σ ≫ g) (A.fam.restr (cubeLift σ) g a))
          (A.fam.restr σ (CubeCat.face0 J ≫ g) (A.fam.restr (CubeCat.face0 J) g a)) := by
        refine (heq_of_eq (A.fam.restr_comp (CubeCat.face0 L) (cubeLift σ) g a).symm).trans ?_
        exact (A.fam.restr_heq_of_eq (face0_cubeLift σ) g a).trans
          (heq_of_eq (A.fam.restr_comp σ (CubeCat.face0 J) g a))
      have hval : ∀ (g₁ g₂ : L ⟶ CubeCat.zero) (_ : g₁ = g₂)
          (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
          (s₁ : PushDepToZeroElem P.fam g₁ a₁) (s₂ : PushDepToZeroElem P.fam g₂ a₂),
          HEq s₁ s₂ → HEq (s₁.val τ f) (s₂.val τ f) := by
        rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
      have hb' := hval _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) _ _ ha0_heq _ _ hb₀'
      dsimp only [pushDepToZeroFam] at hb'
      exact (cast_heq _ _).symm.trans hb'.symm

/-- Dependent fibrant pushforward `pushDepToZero P : DepFibFam.{0} A`. -/
def pushDepToZero {K : CubeCat} {A : FibFam.{0} CubeCat.zero}
    (P : DepFibFam.{0} (A.pull (CubeCat.toZero K))) : DepFibFam.{0} A where
  fam := pushDepToZeroFam P.fam
  comp := pushDepToZeroComp P

/-- Context-polymorphic dependent eliminator from `(fibReplFam X).pull (CubeCat.toZero K)`
    into ANY `P : DepFibFam.{0} ((fibReplFam X).pull (CubeCat.toZero K))`. -/
def fibReplIndOverZero {K : CubeCat} (X : HSFam.{0} CubeCat.zero)
    (P : DepFibFam.{0} ((fibReplFam X).pull (CubeCat.toZero K)))
    (s : ∀ {J : CubeCat} (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      P.fam.fiber f (fibReplEta X (f ≫ CubeCat.toZero K) x))
    (hs : ∀ {L J : CubeCat} (σ : L ⟶ J) (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ (f ≫ CubeCat.toZero K) x)))
    {J : CubeCat} (f : J ⟶ K) (a : (fibReplFam X).fam.fiber (f ≫ CubeCat.toZero K)) :
    P.fam.fiber f a :=
  let s' : ∀ {M : CubeCat} (g : M ⟶ CubeCat.zero) (x : X.fiber g),
      (pushDepToZero P).fam.fiber g (fibReplEta X g x) :=
    fun {M} g x =>
      { val := fun {L} τ h =>
          cast (congrArg (P.fam.fiber h) (by
            apply eq_of_heq
            have hcast : ∀ (g₁ g₂ : L ⟶ CubeCat.zero) (hg : g₁ = g₂) (y : X.fiber g₁),
                HEq (fibReplEta X g₂ (cast (congrArg X.fiber hg) y)) (fibReplEta X g₁ y) := by
              rintro _ _ rfl _; rfl
            exact (hcast _ _ (cubeCat_toZero_eq _ _) _).trans
              ((heq_of_eq (fibReplEta_restr X τ g x).symm).trans (cast_heq _ _).symm)))
            (s h (cast (congrArg X.fiber (cubeCat_toZero_eq (τ ≫ g) (h ≫ CubeCat.toZero K))) (X.restr τ g x)))
        nat := fun {N L} σ τ h => by
          refine (?_ : HEq _ _).trans (cast_heq _ _).symm
          have hcast : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (h ≫ CubeCat.toZero K)) (ha : a₁ = a₂)
              (b : P.fam.fiber h a₁),
              HEq (P.fam.restr σ h (cast (congrArg (P.fam.fiber h) ha) b)) (P.fam.restr σ h b) := by
            rintro _ _ rfl _; rfl
          refine (hcast _ _ (by
            apply eq_of_heq
            have hcast' : ∀ (g₁ g₂ : L ⟶ CubeCat.zero) (hg : g₁ = g₂) (y : X.fiber g₁),
                HEq (fibReplEta X g₂ (cast (congrArg X.fiber hg) y)) (fibReplEta X g₁ y) := by
              rintro _ _ rfl _; rfl
            exact (hcast' _ _ (cubeCat_toZero_eq _ _) _).trans
              ((heq_of_eq (fibReplEta_restr X τ g x).symm).trans (cast_heq _ _).symm)) _).trans ?_
          refine (hs σ h _).trans ?_
          have haux : ∀ (x₁ x₂ : X.fiber ((σ ≫ h) ≫ CubeCat.toZero K)), x₁ = x₂ → HEq (s (σ ≫ h) x₁) (s (σ ≫ h) x₂) := by
            rintro _ _ rfl; rfl
          refine haux _ _ (eq_of_heq ?_)
          have hcast2 : ∀ (g₁ g₂ : L ⟶ CubeCat.zero) (hg : g₁ = g₂) (y : X.fiber g₁),
              HEq (X.restr σ g₂ (cast (congrArg X.fiber hg) y)) (X.restr σ g₁ y) := by
            rintro _ _ rfl _; rfl
          exact (hcast2 _ _ (cubeCat_toZero_eq _ _) _).trans
            ((heq_of_eq (X.restr_comp σ τ g x).symm).trans (cast_heq _ _).symm) }
  let hs' : ∀ {N M : CubeCat} (σ : N ⟶ M) (g : M ⟶ CubeCat.zero) (x : X.fiber g),
      HEq ((pushDepToZero P).fam.restr σ g (s' g x)) (s' (σ ≫ g) (X.restr σ g x)) := by
    intro N M σ g x
    have haux : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (σ ≫ g)) (_ : a₁ = a₂)
        (s₁ : PushDepToZeroElem P.fam (σ ≫ g) a₁) (s₂ : PushDepToZeroElem P.fam (σ ≫ g) a₂),
        (∀ {L} (τ : L ⟶ N) (h : L ⟶ K), HEq (s₁.val τ h) (s₂.val τ h)) → HEq s₁ s₂ := by
      rintro _ _ rfl s₁ s₂ h'
      exact heq_of_eq (PushDepToZeroElem.ext (fun τ h => eq_of_heq (h' τ h)))
    refine haux _ _ (fibReplEta_restr X σ g x) _ _ ?_
    intro L τ h
    dsimp only [pushDepToZero, pushDepToZeroFam, s']
    refine ((cast_heq _ _).trans ((cast_heq _ _).trans (?_ : HEq _ _))).trans (cast_heq _ _).symm
    have haux2 : ∀ (x₁ x₂ : X.fiber (h ≫ CubeCat.toZero K)), x₁ = x₂ → HEq (s h x₁) (s h x₂) := by
      rintro _ _ rfl; rfl
    refine haux2 _ _ (eq_of_heq ?_)
    exact (cast_heq _ _).trans ((heq_of_eq (X.restr_comp τ σ g x)).trans (cast_heq _ _).symm)
  cast (congrArg (P.fam.fiber f) (by
    apply eq_of_heq
    exact (cast_heq _ _).trans (heq_of_eq ((fibReplFam X).fam.restr_id (f ≫ CubeCat.toZero K) a))))
    ((fibReplInd X (pushDepToZero P) s' hs' (f ≫ CubeCat.toZero K) a).val (𝟙 J) f)

theorem fibReplIndOverZero_eta {K : CubeCat} (X : HSFam.{0} CubeCat.zero)
    (P : DepFibFam.{0} ((fibReplFam X).pull (CubeCat.toZero K)))
    (s : ∀ {J : CubeCat} (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      P.fam.fiber f (fibReplEta X (f ≫ CubeCat.toZero K) x))
    (hs : ∀ {L J : CubeCat} (σ : L ⟶ J) (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ (f ≫ CubeCat.toZero K) x)))
    {J : CubeCat} (f : J ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)) :
    fibReplIndOverZero X P s hs f (fibReplEta X (f ≫ CubeCat.toZero K) x) = s f x := by
  apply eq_of_heq
  dsimp only [fibReplIndOverZero]
  refine (cast_heq _ _).trans ?_
  rw [fibReplInd_eta]
  dsimp only
  refine (cast_heq _ _).trans ?_
  have haux : ∀ (x₁ x₂ : X.fiber (f ≫ CubeCat.toZero K)), x₁ = x₂ → HEq (s f x₁) (s f x₂) := by
    rintro _ _ rfl; rfl
  exact haux _ _ (eq_of_heq ((cast_heq _ _).trans (heq_of_eq (X.restr_id (f ≫ CubeCat.toZero K) x))))

/-! ## 3. Presheaf Circle `S1Pre` and Kan-Fibrant Circle `cubicalS1` -/

/-- Raw generators of the presheaf circle at cube `J`: `base` and `loop r` for `r : FreeDM J.dim`. -/
inductive S1Raw (J : CubeCat) : Type 0
  | base : S1Raw J
  | loop (r : FreeDM J.dim) : S1Raw J

/-- Endpoint identifications `loop ⊥ = base` and `loop ⊤ = base`. -/
inductive S1Rel (J : CubeCat) : S1Raw J → S1Raw J → Prop
  | loop_bot : S1Rel J (.loop FreeDM.bot) .base
  | loop_top : S1Rel J (.loop FreeDM.top) .base

/-- Restriction on `S1Raw`. -/
def S1Raw.restr {K J : CubeCat} (σ : K ⟶ J) : S1Raw J → S1Raw K
  | .base => .base
  | .loop r => .loop (FreeDM.subst σ r)

/-- The presheaf circle `S1Pre : HSFam.{0} CubeCat.zero`. -/
def S1Pre : HSFam.{0} CubeCat.zero where
  fiber {J} _ := Quot (S1Rel J)
  restr {K J} σ _ := Quot.lift (fun x => Quot.mk (S1Rel K) (S1Raw.restr σ x)) (by
    intro x y h
    cases h with
    | loop_bot => exact Quot.sound S1Rel.loop_bot
    | loop_top => exact Quot.sound S1Rel.loop_top)
  restr_id {J} _ x := by
    induction x using Quot.ind with
    | _ r =>
      cases r with
      | base => rfl
      | loop t =>
        exact congrArg (fun x => Quot.mk (S1Rel J) (.loop x)) (FreeDM.subst_id t)
  restr_comp {L K J} h σ _ x := by
    induction x using Quot.ind with
    | _ r =>
      cases r with
      | base => rfl
      | loop t =>
        exact congrArg (fun x => Quot.mk (S1Rel L) (.loop x)) (FreeDM.subst_comp h σ t)

/-- The Kan-fibrant cubical circle `cubicalS1 : FibFam.{0} CubeCat.zero` at universe level `0`! -/
def cubicalS1 : FibFam.{0} CubeCat.zero := fibReplFam S1Pre

/-- The basepoint `base : S1` over any morphism `f : J ⟶ CubeCat.zero`. -/
def cubicalS1Base {J : CubeCat} {f : J ⟶ CubeCat.zero} : cubicalS1.fam.fiber f :=
  fibReplEta S1Pre f (Quot.mk _ .base)

/-- The loop generator `loop r : S1` over any morphism `f : J ⟶ CubeCat.zero`
    and interval coordinate `r : FreeDM J.dim`. -/
def cubicalS1Loop {J : CubeCat} {f : J ⟶ CubeCat.zero} (r : FreeDM J.dim) : cubicalS1.fam.fiber f :=
  fibReplEta S1Pre f (Quot.mk _ (.loop r))

theorem cubicalS1Base_restr {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ CubeCat.zero) :
    cubicalS1.fam.restr σ f (cubicalS1Base (f := f)) = cubicalS1Base (f := σ ≫ f) :=
  fibReplEta_restr S1Pre σ f (Quot.mk _ .base)

theorem cubicalS1Loop_restr {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ CubeCat.zero) (r : FreeDM J.dim) :
    cubicalS1.fam.restr σ f (cubicalS1Loop (f := f) r) =
      cubicalS1Loop (f := σ ≫ f) (FreeDM.subst σ r) :=
  fibReplEta_restr S1Pre σ f (Quot.mk _ (.loop r))

theorem cubicalS1Loop_bot {J : CubeCat} {f : J ⟶ CubeCat.zero} :
    cubicalS1Loop (f := f) FreeDM.bot = cubicalS1Base (f := f) :=
  congrArg (fibReplEta S1Pre f) (Quot.sound S1Rel.loop_bot)

theorem cubicalS1Loop_top {J : CubeCat} {f : J ⟶ CubeCat.zero} :
    cubicalS1Loop (f := f) FreeDM.top = cubicalS1Base (f := f) :=
  congrArg (fibReplEta S1Pre f) (Quot.sound S1Rel.loop_top)

/-- The loop of `cubicalS1` as a cubical path `(pshPathFam cubicalS1.fam base base).fiber f`! -/
def cubicalS1LoopPath {J : CubeCat} (f : J ⟶ CubeCat.zero) :
    (pshPathFam cubicalS1.fam (cubicalS1Base (f := 𝟙 CubeCat.zero)) (cubicalS1Base (f := 𝟙 CubeCat.zero))).fiber f :=
  ⟨cubicalS1Loop (f := CubeCat.wk J ≫ f) (CubeCat.snd J CubeCat.one 0),
    ⟨by
      rw [cubicalS1Loop_restr]
      have h0 : FreeDM.subst (CubeCat.face0 J) (CubeCat.snd J CubeCat.one 0) = FreeDM.bot :=
        congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
      rw [h0, cubicalS1Loop_bot, cubicalS1Base_restr]
      have hc : ∀ (u₁ u₂ : J ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _),
    by
      rw [cubicalS1Loop_restr]
      have h1 : FreeDM.subst (CubeCat.face1 J) (CubeCat.snd J CubeCat.one 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i1)) 0
      rw [h1, cubicalS1Loop_top, cubicalS1Base_restr]
      have hc : ∀ (u₁ u₂ : J ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)⟩⟩

/-- The loop of `cubicalS1` as a `SwanIdElem` (with strict `J`-computation) over `f : J ⟶ CubeCat.zero`! -/
def cubicalS1LoopSwan {J : CubeCat} (f : J ⟶ CubeCat.zero) :
    SwanIdElem cubicalS1.fam (cubicalS1Base (f := 𝟙 CubeCat.zero)) (cubicalS1Base (f := 𝟙 CubeCat.zero)) f :=
  ⟨(cubicalS1LoopPath f, Face.bot), fun _ h => False.elim (Face.not_holds_bot h)⟩

/-! ## 4. Non-Dependent (`cubicalS1Rec`) and Dependent (`cubicalS1Ind`) Eliminators -/

def dmToOne {L : CubeCat} (t : FreeDM L.dim) : L ⟶ CubeCat.one := fun _ => t

theorem pair_dmToOne_bot {L K : CubeCat} (g : L ⟶ K) :
    CubeCat.pair g (dmToOne FreeDM.bot) = g ≫ CubeCat.face0 K := by
  apply CubeCat.prod_hom_ext
  · change CubeCat.pair g (dmToOne FreeDM.bot) ≫ CubeCat.wk K = (g ≫ CubeCat.face0 K) ≫ CubeCat.wk K
    rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact CubeCat.pair_fst ..
  · rw [CubeCat.pair_snd, Category.assoc]
    have h0 : CubeCat.face0 K ≫ CubeCat.snd K CubeCat.one = CubeCat.toZero K ≫ CubeCat.i0 :=
      CubeCat.pair_snd ..
    rw [h0]; funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => rfl

theorem pair_dmToOne_top {L K : CubeCat} (g : L ⟶ K) :
    CubeCat.pair g (dmToOne FreeDM.top) = g ≫ CubeCat.face1 K := by
  apply CubeCat.prod_hom_ext
  · change CubeCat.pair g (dmToOne FreeDM.top) ≫ CubeCat.wk K = (g ≫ CubeCat.face1 K) ≫ CubeCat.wk K
    rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact CubeCat.pair_fst ..
  · rw [CubeCat.pair_snd, Category.assoc]
    have h1 : CubeCat.face1 K ≫ CubeCat.snd K CubeCat.one = CubeCat.toZero K ≫ CubeCat.i1 :=
      CubeCat.pair_snd ..
    rw [h1]; funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => rfl

/-- Universe-polymorphic non-dependent eliminator for `cubicalS1` into ANY `Y : FibFam.{u} K`
    (any context `K`, any universe `u`, including `fibU` at `u = 1`!). -/
def cubicalS1Rec {K : CubeCat} (Y : FibFam.{u} K)
    (b : Y.fam.fiber (𝟙 K))
    (ℓ : (pshPathFam Y.fam b b).fiber (𝟙 K))
    {J : CubeCat} (f : J ⟶ K) (x : cubicalS1.fam.fiber (f ≫ CubeCat.toZero K)) :
    Y.fam.fiber f :=
  let η : ∀ {L : CubeCat} (g : L ⟶ K), S1Pre.fiber (g ≫ CubeCat.toZero K) → Y.fam.fiber g :=
    fun {L} g => Quot.lift (fun r => match r with
      | .base => cast (congrArg Y.fam.fiber (Category.comp_id g)) (Y.fam.restr g (𝟙 K) b)
      | .loop t =>
          cast (congrArg Y.fam.fiber (by
            change (CubeCat.pair g (dmToOne t) ≫ CubeCat.fst K CubeCat.one) ≫ 𝟙 K = g
            rw [Category.comp_id, CubeCat.pair_fst]))
            (Y.fam.restr (CubeCat.pair g (dmToOne t)) (CubeCat.wk K ≫ 𝟙 K) ℓ.1)) (by
      intro r₁ r₂ hr
      cases hr with
      | loop_bot =>
        apply eq_of_heq
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have h1 := Y.fam.restr_heq_of_eq (pair_dmToOne_bot g) (CubeCat.wk K ≫ 𝟙 K) ℓ.1
        refine h1.trans ((heq_of_eq (Y.fam.restr_comp g (CubeCat.face0 K) (CubeCat.wk K ≫ 𝟙 K) ℓ.1)).trans ?_)
        have haux : ∀ (f₁ f₂ : K ⟶ K) (_ : f₁ = f₂) (y₁ : Y.fam.fiber f₁) (y₂ : Y.fam.fiber f₂),
            HEq y₁ y₂ → HEq (Y.fam.restr g f₁ y₁) (Y.fam.restr g f₂ y₂) := by
          rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
        exact (haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ ℓ.2.1).trans
          (haux _ _ (Category.id_comp (𝟙 K)) _ _ (heq_of_eq (Y.fam.restr_id (𝟙 K) b)))
      | loop_top =>
        apply eq_of_heq
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have h1 := Y.fam.restr_heq_of_eq (pair_dmToOne_top g) (CubeCat.wk K ≫ 𝟙 K) ℓ.1
        refine h1.trans ((heq_of_eq (Y.fam.restr_comp g (CubeCat.face1 K) (CubeCat.wk K ≫ 𝟙 K) ℓ.1)).trans ?_)
        have haux : ∀ (f₁ f₂ : K ⟶ K) (_ : f₁ = f₂) (y₁ : Y.fam.fiber f₁) (y₂ : Y.fam.fiber f₂),
            HEq y₁ y₂ → HEq (Y.fam.restr g f₁ y₁) (Y.fam.restr g f₂ y₂) := by
          rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
        exact (haux _ _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _ _ ℓ.2.2).trans
          (haux _ _ (Category.id_comp (𝟙 K)) _ _ (heq_of_eq (Y.fam.restr_id (𝟙 K) b))))
  let hη : ∀ {M L : CubeCat} (σ : M ⟶ L) (g : L ⟶ K) (r : S1Pre.fiber (g ≫ CubeCat.toZero K)),
      Y.fam.restr σ g (η g r) = η (σ ≫ g) (S1Pre.restr σ (g ≫ CubeCat.toZero K) r) := by
    intro M L σ g r
    induction r using Quot.ind with
    | _ r =>
      cases r with
      | base =>
        apply eq_of_heq
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) y)) (Y.fam.restr σ f₁ y) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (Category.comp_id g) _).trans ?_
        exact (heq_of_eq (Y.fam.restr_comp σ g (𝟙 K) b).symm).trans (cast_heq _ _).symm
      | loop t =>
        apply eq_of_heq
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) y)) (Y.fam.restr σ f₁ y) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (by
          change (CubeCat.pair g (dmToOne t) ≫ CubeCat.fst K CubeCat.one) ≫ 𝟙 K = g
          rw [Category.comp_id, CubeCat.pair_fst]) _).trans ?_
        refine (heq_of_eq (Y.fam.restr_comp σ (CubeCat.pair g (dmToOne t)) (CubeCat.wk K ≫ 𝟙 K) ℓ.1).symm).trans ?_
        have hpair : σ ≫ CubeCat.pair g (dmToOne t) = CubeCat.pair (σ ≫ g) (dmToOne (FreeDM.subst σ t)) := by
          apply CubeCat.prod_hom_ext
          · rw [Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst]
          · rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]; rfl
        exact (Y.fam.restr_heq_of_eq hpair (CubeCat.wk K ≫ 𝟙 K) ℓ.1).trans (cast_heq _ _).symm
  fibReplRecOverZero S1Pre Y η hη f x

/-- Strict β-rule on `base`: `cubicalS1Rec Y b ℓ (𝟙 K) cubicalS1Base = b`! -/
theorem cubicalS1Rec_base {K : CubeCat} (Y : FibFam.{u} K)
    (b : Y.fam.fiber (𝟙 K)) (ℓ : (pshPathFam Y.fam b b).fiber (𝟙 K)) :
    cubicalS1Rec Y b ℓ (𝟙 K) cubicalS1Base = b := by
  dsimp only [cubicalS1Rec, cubicalS1Base]
  rw [fibReplRecOverZero_eta]
  apply eq_of_heq
  exact (cast_heq _ _).trans (heq_of_eq (Y.fam.restr_id (𝟙 K) b))

/-- Strict β-rule on `loop`: `cubicalS1Rec Y b ℓ (CubeCat.wk K) (cubicalS1Loop (snd K 1 0)) ≍ ℓ.1`! -/
theorem cubicalS1Rec_loop {K : CubeCat} (Y : FibFam.{u} K)
    (b : Y.fam.fiber (𝟙 K)) (ℓ : (pshPathFam Y.fam b b).fiber (𝟙 K)) :
    HEq (cubicalS1Rec Y b ℓ (CubeCat.wk K) (cubicalS1Loop (CubeCat.snd K CubeCat.one 0))) ℓ.1 := by
  dsimp only [cubicalS1Rec, cubicalS1Loop]
  rw [fibReplRecOverZero_eta]
  refine (cast_heq _ _).trans ?_
  have hpair : CubeCat.pair (CubeCat.wk K) (dmToOne (CubeCat.snd K CubeCat.one 0)) =
      𝟙 (CubeCat.prod K CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · dsimp only [CubeCat.wk]; rw [CubeCat.pair_fst, Category.id_comp]
    · rw [CubeCat.pair_snd, Category.id_comp]; funext k
      rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  exact (Y.fam.restr_heq_of_eq hpair (CubeCat.wk K ≫ 𝟙 K) ℓ.1).trans
    (heq_of_eq (Y.fam.restr_id (CubeCat.wk K ≫ 𝟙 K) ℓ.1))

/-- Pullback functoriality of `cubicalS1Rec` along any `σ : K' ⟶ K`. -/
theorem cubicalS1Rec_pull {K' K : CubeCat} (σ : K' ⟶ K) (Y : FibFam.{u} K)
    (b : Y.fam.fiber (𝟙 K)) (ℓ : (pshPathFam Y.fam b b).fiber (𝟙 K))
    (b' : (Y.pull σ).fam.fiber (𝟙 K')) (ℓ' : (pshPathFam (Y.pull σ).fam b' b').fiber (𝟙 K'))
    (hb : HEq b' (Y.fam.restr σ (𝟙 K) b))
    (hℓ : HEq ℓ'.1 (Y.fam.restr (cubeLift σ) (CubeCat.wk K ≫ 𝟙 K) ℓ.1))
    {J : CubeCat} (f : J ⟶ K') (x : cubicalS1.fam.fiber (f ≫ CubeCat.toZero K')) :
    cubicalS1Rec (Y.pull σ) b' ℓ' f x =
      cubicalS1Rec Y b ℓ (f ≫ σ)
        (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) x) := by
  dsimp only [cubicalS1Rec]
  refine (fibReplRecOverZero_pull σ S1Pre Y _ _ _ _ ?_ f x).symm
  intro M g r
  induction r using Quot.ind with
  | _ r =>
    have hcast : ∀ (g₁ g₂ : M ⟶ CubeCat.zero) (_ : g₁ = g₂) (q : S1Pre.fiber g₁),
        cast (congrArg S1Pre.fiber ‹g₁ = g₂›) q = q := by rintro _ _ rfl _; rfl
    rw [hcast _ _ (cubeCat_toZero_eq _ _)]
    cases r with
    | base =>
      dsimp only [FibFam.pull, HSFam.pull]
      apply eq_of_heq
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hr : HEq (Y.fam.restr g (𝟙 K' ≫ σ) b') (Y.fam.restr g (σ ≫ 𝟙 K) (Y.fam.restr σ (𝟙 K) b)) := by
        have hc : ∀ (u₁ u₂ : K' ⟶ K) (_ : u₁ = u₂) (y₁ : Y.fam.fiber u₁) (y₂ : Y.fam.fiber u₂) (_ : HEq y₁ y₂),
            HEq (Y.fam.restr g u₁ y₁) (Y.fam.restr g u₂ y₂) := by
          rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
        exact hc _ _ (by rw [Category.id_comp, Category.comp_id]) _ _ hb
      exact (heq_of_eq (Y.fam.restr_comp g σ (𝟙 K) b)).trans hr.symm
    | loop t =>
      dsimp only [FibFam.pull, HSFam.pull]
      apply eq_of_heq
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hpair : CubeCat.pair (g ≫ σ) (dmToOne t) = CubeCat.pair g (dmToOne t) ≫ cubeLift σ := by
        apply CubeCat.prod_hom_ext
        · change CubeCat.pair (g ≫ σ) (dmToOne t) ≫ CubeCat.wk K = (CubeCat.pair g (dmToOne t) ≫ cubeLift σ) ≫ CubeCat.wk K
          rw [Category.assoc, cubeLift_wk, ← Category.assoc]
          dsimp only [CubeCat.wk]
          rw [CubeCat.pair_fst, CubeCat.pair_fst]
        · have hs : cubeLift σ ≫ CubeCat.snd K CubeCat.one = CubeCat.snd K' CubeCat.one := CubeCat.pair_snd ..
          rw [Category.assoc, hs, CubeCat.pair_snd, CubeCat.pair_snd]
      refine (Y.fam.restr_heq_of_eq hpair (CubeCat.wk K ≫ 𝟙 K) ℓ.1).trans ?_
      refine (heq_of_eq (Y.fam.restr_comp (CubeCat.pair g (dmToOne t)) (cubeLift σ) (CubeCat.wk K ≫ 𝟙 K) ℓ.1)).trans ?_
      have hc : ∀ (u₁ u₂ : CubeCat.prod K' CubeCat.one ⟶ K) (_ : u₁ = u₂)
          (y₁ : Y.fam.fiber u₁) (y₂ : Y.fam.fiber u₂) (_ : HEq y₁ y₂),
          HEq (Y.fam.restr (CubeCat.pair g (dmToOne t)) u₁ y₁)
              (Y.fam.restr (CubeCat.pair g (dmToOne t)) u₂ y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      exact (hc _ _ (by rw [Category.comp_id, Category.comp_id, cubeLift_wk]) _ _ hℓ).symm

/-- Naturality of `cubicalS1Rec` under cube restriction. -/
theorem cubicalS1Rec_restr {K L J : CubeCat} (Y : FibFam.{u} K)
    (b : Y.fam.fiber (𝟙 K)) (ℓ : (pshPathFam Y.fam b b).fiber (𝟙 K))
    (σ : L ⟶ J) (f : J ⟶ K) (x : cubicalS1.fam.fiber (f ≫ CubeCat.toZero K)) :
    Y.fam.restr σ f (cubicalS1Rec Y b ℓ f x) =
      cubicalS1Rec Y b ℓ (σ ≫ f) (cubicalS1.fam.restr σ (f ≫ CubeCat.toZero K) x) := by
  dsimp only [cubicalS1Rec]
  exact fibReplRecOverZero_restr S1Pre Y _ _ σ f x

/-- Dependent eliminator for `cubicalS1` into ANY `P : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K))`! -/
def cubicalS1Ind {K : CubeCat}
    (P : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K)))
    (b : P.fam.fiber (𝟙 K) cubicalS1Base)
    (ℓ : P.fam.fiber (CubeCat.wk K) (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
    (hℓ0 : HEq (P.fam.restr (CubeCat.face0 K) (CubeCat.wk K) ℓ) b)
    (hℓ1 : HEq (P.fam.restr (CubeCat.face1 K) (CubeCat.wk K) ℓ) b)
    {J : CubeCat} (f : J ⟶ K) (x : cubicalS1.fam.fiber (f ≫ CubeCat.toZero K)) :
    P.fam.fiber f x :=
  let evalS1Raw : ∀ {L : CubeCat} (g : L ⟶ K) (r' : S1Raw L),
      P.fam.fiber g (fibReplEta S1Pre (g ≫ CubeCat.toZero K) (Quot.mk _ r')) :=
    fun {L} g r' => match r' with
      | .base =>
          cast (by
            have hgen : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
                (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
                (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)),
                HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
              rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
            refine hgen (g ≫ 𝟙 K) g (Category.comp_id g) _ _ ?_
            dsimp only [FibFam.pull, HSFam.pull]
            rw [cubicalS1Base_restr]
            have hc : ∀ (u₁ u₂ : L ⟶ CubeCat.zero), u₁ = u₂ →
                HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
            exact hc _ _ (cubeCat_toZero_eq _ _))
            (P.fam.restr g (𝟙 K) b)
      | .loop t =>
          cast (by
            have hgen : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
                (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
                (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)),
                HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
              rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
            refine hgen (CubeCat.pair g (dmToOne t) ≫ CubeCat.wk K) g (CubeCat.pair_fst ..) _ _ ?_
            dsimp only [FibFam.pull, HSFam.pull]
            rw [cubicalS1Loop_restr]
            have ht : FreeDM.subst (CubeCat.pair g (dmToOne t)) (CubeCat.snd K CubeCat.one 0) = t :=
              congrFun (CubeCat.pair_snd g (dmToOne t)) 0
            rw [ht]
            have hc : ∀ (u₁ u₂ : L ⟶ CubeCat.zero), u₁ = u₂ →
                HEq (cubicalS1Loop (f := u₁) t) (cubicalS1Loop (f := u₂) t) := by rintro _ _ rfl; rfl
            exact hc _ _ (cubeCat_toZero_eq _ _))
            (P.fam.restr (CubeCat.pair g (dmToOne t)) (CubeCat.wk K) ℓ)
  let s : ∀ {L : CubeCat} (g : L ⟶ K) (r : S1Pre.fiber (g ≫ CubeCat.toZero K)),
      P.fam.fiber g (fibReplEta S1Pre (g ≫ CubeCat.toZero K) r) :=
    fun {L} g r => @Quot.rec _ _ (fun r' => P.fam.fiber g (fibReplEta S1Pre (g ≫ CubeCat.toZero K) r'))
      (evalS1Raw g)
      (fun r₁ r₂ hr => by
        have hheq : HEq (evalS1Raw g r₁) (evalS1Raw g r₂) := by
          cases hr with
          | loop_bot =>
            dsimp only [evalS1Raw]
            refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
            refine (P.fam.restr_heq_of_eq (pair_dmToOne_bot g) (CubeCat.wk K) ℓ).trans ?_
            refine (P.fam.restr_comp g (CubeCat.face0 K) (CubeCat.wk K) _ ℓ).trans ?_
            refine P.fam.restr_heq_of_heq g (by rw [CubeCat.face0_wk]) ?_ hℓ0
            dsimp only [FibFam.pull, HSFam.pull]
            rw [cubicalS1Loop_restr]
            have h0 : FreeDM.subst (CubeCat.face0 K) (CubeCat.snd K CubeCat.one 0) = FreeDM.bot :=
              congrFun (CubeCat.pair_snd (𝟙 K) (CubeCat.toZero K ≫ CubeCat.i0)) 0
            rw [h0, cubicalS1Loop_bot]
            have hc : ∀ (u₁ u₂ : K ⟶ CubeCat.zero), u₁ = u₂ →
                HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
            exact hc _ _ (cubeCat_toZero_eq _ _)
          | loop_top =>
            dsimp only [evalS1Raw]
            refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
            refine (P.fam.restr_heq_of_eq (pair_dmToOne_top g) (CubeCat.wk K) ℓ).trans ?_
            refine (P.fam.restr_comp g (CubeCat.face1 K) (CubeCat.wk K) _ ℓ).trans ?_
            refine P.fam.restr_heq_of_heq g (by rw [CubeCat.face1_wk]) ?_ hℓ1
            dsimp only [FibFam.pull, HSFam.pull]
            rw [cubicalS1Loop_restr]
            have h1 : FreeDM.subst (CubeCat.face1 K) (CubeCat.snd K CubeCat.one 0) = FreeDM.top :=
              congrFun (CubeCat.pair_snd (𝟙 K) (CubeCat.toZero K ≫ CubeCat.i1)) 0
            rw [h1, cubicalS1Loop_top]
            have hc : ∀ (u₁ u₂ : K ⟶ CubeCat.zero), u₁ = u₂ →
                HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
            exact hc _ _ (cubeCat_toZero_eq _ _)
        have hrec : ∀ {a₁ a₂ : S1Pre.fiber (g ≫ CubeCat.toZero K)} (he : a₁ = a₂)
            (u : P.fam.fiber g (fibReplEta S1Pre (g ≫ CubeCat.toZero K) a₁))
            (v : P.fam.fiber g (fibReplEta S1Pre (g ≫ CubeCat.toZero K) a₂)),
            HEq u v → (he ▸ u) = v := by
          rintro _ _ rfl _ _ huv; exact eq_of_heq huv
        exact hrec (Quot.sound hr) _ _ hheq) r
  let hs : ∀ {M L : CubeCat} (σ : M ⟶ L) (g : L ⟶ K) (r : S1Pre.fiber (g ≫ CubeCat.toZero K)),
      HEq (P.fam.restr σ g (s g r)) (s (σ ≫ g) (S1Pre.restr σ (g ≫ CubeCat.toZero K) r)) := by
    intro M L σ g r
    induction r using Quot.ind with
    | _ r =>
      cases r with
      | base =>
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
            (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
            (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)) (ha : HEq a₁ a₂)
            (y : P.fam.fiber f₁ a₁),
            HEq (P.fam.restr σ f₂ (cast (by subst hf; cases eq_of_heq ha; rfl : P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂) y))
              (P.fam.restr σ f₁ y) := by
          rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
        have hba : HEq (cubicalS1.fam.restr g (𝟙 K ≫ CubeCat.toZero K) cubicalS1Base) (cubicalS1Base (f := g ≫ CubeCat.toZero K)) := by
          rw [cubicalS1Base_restr]
        have hcast_r : HEq (evalS1Raw (σ ≫ g) .base) (P.fam.restr (σ ≫ g) (𝟙 K) b) := cast_heq _ _
        refine (hcast _ _ (Category.comp_id g) _ _ hba _).trans ?_
        exact (P.fam.restr_comp σ g (𝟙 K) cubicalS1Base b).symm.trans hcast_r.symm
      | loop t =>
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂)
            (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
            (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)) (ha : HEq a₁ a₂)
            (y : P.fam.fiber f₁ a₁),
            HEq (P.fam.restr σ f₂ (cast (by subst hf; cases eq_of_heq ha; rfl : P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂) y))
              (P.fam.restr σ f₁ y) := by
          rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
        have hla : HEq (cubicalS1.fam.restr (CubeCat.pair g (dmToOne t)) (CubeCat.wk K ≫ CubeCat.toZero K)
              (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
            (cubicalS1Loop (f := g ≫ CubeCat.toZero K) t) := by
          rw [cubicalS1Loop_restr]
          have ht : FreeDM.subst (CubeCat.pair g (dmToOne t)) (CubeCat.snd K CubeCat.one 0) = t :=
            congrFun (CubeCat.pair_snd g (dmToOne t)) 0
          rw [ht]
          have hc : ∀ (u₁ u₂ : L ⟶ CubeCat.zero), u₁ = u₂ →
              HEq (cubicalS1Loop (f := u₁) t) (cubicalS1Loop (f := u₂) t) := by rintro _ _ rfl; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _)
        refine (hcast _ _ (CubeCat.pair_fst ..) _ _ hla _).trans ?_
        refine (P.fam.restr_comp σ (CubeCat.pair g (dmToOne t)) (CubeCat.wk K) _ ℓ).symm.trans ?_
        have hpair : σ ≫ CubeCat.pair g (dmToOne t) = CubeCat.pair (σ ≫ g) (dmToOne (FreeDM.subst σ t)) := by
          apply CubeCat.prod_hom_ext
          · rw [Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst]
          · rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]; rfl
        exact (P.fam.restr_heq_of_eq hpair (CubeCat.wk K) ℓ).trans (cast_heq _ _).symm
  fibReplIndOverZero S1Pre P s hs f x

/-- Strict β-rule on `base` for dependent `cubicalS1Ind`! -/
theorem cubicalS1Ind_base {K : CubeCat}
    (P : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K)))
    (b : P.fam.fiber (𝟙 K) cubicalS1Base)
    (ℓ : P.fam.fiber (CubeCat.wk K) (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
    (hℓ0 : HEq (P.fam.restr (CubeCat.face0 K) (CubeCat.wk K) ℓ) b)
    (hℓ1 : HEq (P.fam.restr (CubeCat.face1 K) (CubeCat.wk K) ℓ) b) :
    cubicalS1Ind P b ℓ hℓ0 hℓ1 (𝟙 K) cubicalS1Base = b := by
  dsimp only [cubicalS1Ind, cubicalS1Base]
  rw [fibReplIndOverZero_eta]
  apply eq_of_heq
  exact (cast_heq (by
    have hgen : ∀ (f₁ f₂ : K ⟶ K) (hf : f₁ = f₂)
        (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
        (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)),
        HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
      rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    refine hgen (𝟙 K ≫ 𝟙 K) (𝟙 K) (Category.comp_id (𝟙 K)) _ _ ?_
    dsimp only [FibFam.pull, HSFam.pull]
    rw [cubicalS1Base_restr]
    have hc : ∀ (u₁ u₂ : K ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)) (P.fam.restr (𝟙 K) (𝟙 K) b)).trans (P.fam.restr_id (𝟙 K) cubicalS1Base b)

/-- Strict β-rule on `loop` for dependent `cubicalS1Ind`! -/
theorem cubicalS1Ind_loop {K : CubeCat}
    (P : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K)))
    (b : P.fam.fiber (𝟙 K) cubicalS1Base)
    (ℓ : P.fam.fiber (CubeCat.wk K) (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
    (hℓ0 : HEq (P.fam.restr (CubeCat.face0 K) (CubeCat.wk K) ℓ) b)
    (hℓ1 : HEq (P.fam.restr (CubeCat.face1 K) (CubeCat.wk K) ℓ) b) :
    cubicalS1Ind P b ℓ hℓ0 hℓ1 (CubeCat.wk K) (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)) = ℓ := by
  dsimp only [cubicalS1Ind, cubicalS1Loop]
  rw [fibReplIndOverZero_eta]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  have hpair : CubeCat.pair (CubeCat.wk K) (dmToOne (CubeCat.snd K CubeCat.one 0)) =
      𝟙 (CubeCat.prod K CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · dsimp only [CubeCat.wk]; rw [CubeCat.pair_fst, Category.id_comp]
    · rw [CubeCat.pair_snd, Category.id_comp]; funext k
      rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  exact (P.fam.restr_heq_of_eq hpair (CubeCat.wk K) ℓ).trans (P.fam.restr_id (CubeCat.wk K) _ ℓ)

end Cubical

end

end
