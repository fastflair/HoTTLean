module

public import HoTTLean.Cubical.CubicalFunext

/-!
# Closed Semantic Witness & Syntactic Bridge for Cubical `funext` in `cubicalUHomSeq`

Constructs the closed level-1 morphism
`cubicalFunextWitness : 𝟭_ cSet.{4} ⟶ cubicalUHomSeq[1].Tm`
inhabiting `CubicalFunextCtx.T₀`, together with the `Interpretation.ofType` bridge
`cubicalFunextT₀_mem_ofType` proving that `CubicalFunextCtx.T₀` is the exact
semantic interpretation of
`∀ (A : Type 0) (B : A → Type 0) (f g : (a : A) → B a), (∀ a, Identity (f a) (g a)) → Identity f g`
in `Cubical.cubicalUHomSeq`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-- Syntactic type expression of dependent function extensionality at level 0:
    `∀ (A : Type 0) (B : A → Type 0) (f g : (a : A) → B a), (∀ a, Id (B a) (f a) (g a)) → Id ((a : A) → B a) f g`. -/
def cubicalFunextExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
      (.pi 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))))
        (.pi 0 0 (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))))
          (.pi 0 0
            (.pi 0 0 (.el (.bvar 3))
              (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
                (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
                (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0))))
            (.Id (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))))
              (.bvar 2) (.bvar 1))))))

private theorem cubicalHomOfLe00_eq_id :
    cubicalUHomSeq.homOfLe 0 0 = Hom.id cubicalUHomSeq[0] := by
  simp [UHomSeq.homOfLe]

private theorem cubicalHomOfLe00_extIso_hom {Γ : cSet.{4}} (A : Γ ⟶ cubicalUHomSeq[0].Ty) :
    HEq ((Hom.id cubicalUHomSeq[0]).extCompMapTyIsoExt A).hom (𝟙 (cubicalUHomSeq[0].ext A)) := by
  have hA : A ≫ (Hom.id cubicalUHomSeq[0]).mapTy = A := Category.comp_id A
  have haux : ∀ (A₁ A₂ : Γ ⟶ cubicalUHomSeq[0].Ty) (h : A₁ = A₂)
      (f : cubicalUHomSeq[0].ext A₁ ⟶ cubicalUHomSeq[0].ext A₂),
      f ≫ cubicalUHomSeq[0].disp A₂ = cubicalUHomSeq[0].disp A₁ →
      f ≫ cubicalUHomSeq[0].var A₂ = cubicalUHomSeq[0].var A₁ →
      HEq f (𝟙 (cubicalUHomSeq[0].ext A₂)) := by
    rintro _ _ rfl f hd hv
    refine heq_of_eq ((cubicalUHomSeq[0].disp_pullback _).hom_ext ?_ ?_)
    · rw [hv, Category.id_comp]
    · rw [hd, Category.id_comp]
  exact haux _ _ hA _ (by simp [Hom.extCompMapTyIsoExt, Hom.id]) (by simp [Hom.extCompMapTyIsoExt, Hom.id])

theorem cubicalPolyPi00_Pi {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[0].Ty) :
    (cubicalUHomSeq.polyPi 0 0).Pi B = fibUAtPi B := by
  have h0 : (cubicalUHomSeq.polyPi 0 0).Pi B =
      (PolymorphicPi.ofMonomorphic (fibUAt_polyPi.{0, 4}) (Hom.id cubicalUHomSeq[0]) (Hom.id cubicalUHomSeq[0])).Pi B := by
    change (PolymorphicPi.ofMonomorphic (fibUAt_polyPi.{0, 4})
      (cubicalUHomSeq.homOfLe 0 0) (cubicalUHomSeq.homOfLe 0 0)).Pi B = _
    rw [cubicalHomOfLe00_eq_id]
  rw [h0]
  have haux : ∀ (A₁ A₂ : Γ ⟶ fibUAt.{0, 4}.Ty) (_ : A₁ = A₂)
      (B₁ : fibUAt.{0, 4}.ext A₁ ⟶ fibUAt.{0, 4}.Ty) (B₂ : fibUAt.{0, 4}.ext A₂ ⟶ fibUAt.{0, 4}.Ty),
      HEq B₁ B₂ → fibUAtPi B₁ = fibUAtPi B₂ := by
    rintro _ _ rfl _ _ hB; cases eq_of_heq hB; rfl
  refine haux _ _ (Category.comp_id A) _ B ?_
  have hcomp : ∀ (A₁ : Γ ⟶ cubicalUHomSeq[0].Ty) (_ : A₁ = A)
      (f : cubicalUHomSeq[0].ext A₁ ⟶ cubicalUHomSeq[0].ext A),
      HEq f (𝟙 (cubicalUHomSeq[0].ext A)) →
      HEq (f ≫ B ≫ (Hom.id cubicalUHomSeq[0]).mapTy) B := by
    rintro _ rfl f hf
    cases eq_of_heq hf
    exact heq_of_eq (by simp [Hom.id])
  exact hcomp _ (Category.comp_id A) _ (cubicalHomOfLe00_extIso_hom A)

theorem cubicalPolyPi00_unLam {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[0].Ty)
    (f : Γ ⟶ cubicalUHomSeq[0].Tm)
    (hf : f ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B) :
    (cubicalUHomSeq.polyPi 0 0).unLam B f hf = fibUAtUnLam B f (hf.trans (cubicalPolyPi00_Pi B)) := by
  have h1 : (cubicalUHomSeq.polyPi 0 0).unLam B f hf ≫ (cubicalUHomSeq.homOfLe 0 0).mapTm =
      ((cubicalUHomSeq.homOfLe 0 0).extCompMapTyIsoExt A).inv ≫
        (fibUAt_polyPi.{0, 4}).unLam
          (((cubicalUHomSeq.homOfLe 0 0).extCompMapTyIsoExt A).hom ≫ B ≫ (cubicalUHomSeq.homOfLe 0 0).mapTy) f hf :=
    (cubicalUHomSeq.homOfLe 0 0).pb.lift_fst _ _ _
  have hmapTm : (cubicalUHomSeq.homOfLe 0 0).mapTm = 𝟙 _ := by rw [cubicalHomOfLe00_eq_id]; rfl
  rw [hmapTm, Category.comp_id] at h1
  refine h1.trans ?_
  have haux_id : ∀ (l : Hom cubicalUHomSeq[0] cubicalUHomSeq[0]) (_ : l = Hom.id cubicalUHomSeq[0])
      (hf₁ : f ≫ fibUAt.{0, 4}.tp = fibUAtPi ((l.extCompMapTyIsoExt A).hom ≫ B ≫ l.mapTy)),
      (l.extCompMapTyIsoExt A).inv ≫ fibUAtUnLam ((l.extCompMapTyIsoExt A).hom ≫ B ≫ l.mapTy) f hf₁ =
      fibUAtUnLam B f (hf.trans (cubicalPolyPi00_Pi B)) := by
    rintro _ rfl hf₁
    have hinv : HEq ((Hom.id cubicalUHomSeq[0]).extCompMapTyIsoExt A).inv (𝟙 (cubicalUHomSeq[0].ext A)) := by
      have hcomp := ((Hom.id cubicalUHomSeq[0]).extCompMapTyIsoExt A).hom_inv_id
      have hhom := cubicalHomOfLe00_extIso_hom A
      have hstep : ∀ (A₁ : Γ ⟶ cubicalUHomSeq[0].Ty) (_ : A₁ = A)
          (e : cubicalUHomSeq[0].ext A₁ ≅ cubicalUHomSeq[0].ext A),
          HEq e.hom (𝟙 (cubicalUHomSeq[0].ext A)) → HEq e.inv (𝟙 (cubicalUHomSeq[0].ext A)) := by
        rintro _ rfl e he
        have he_eq : e.hom = 𝟙 _ := eq_of_heq he
        have hi := e.hom_inv_id
        rw [he_eq, Category.id_comp] at hi
        exact heq_of_eq hi
      exact hstep _ (Category.comp_id A) _ hhom
    have hB : HEq (((Hom.id cubicalUHomSeq[0]).extCompMapTyIsoExt A).hom ≫ B ≫ (Hom.id cubicalUHomSeq[0]).mapTy) B := by
      have hstep : ∀ (A₁ : Γ ⟶ cubicalUHomSeq[0].Ty) (_ : A₁ = A)
          (g : cubicalUHomSeq[0].ext A₁ ⟶ cubicalUHomSeq[0].ext A),
          HEq g (𝟙 (cubicalUHomSeq[0].ext A)) → HEq (g ≫ B ≫ (Hom.id cubicalUHomSeq[0]).mapTy) B := by
        rintro _ rfl g hg; cases eq_of_heq hg; exact heq_of_eq (by simp [Hom.id])
      exact hstep _ (Category.comp_id A) _ (cubicalHomOfLe00_extIso_hom A)
    have hfin : ∀ (A₁ A₂ : Γ ⟶ fibUAt.{0, 4}.Ty) (_ : A₁ = A₂)
        (g : fibUAt.{0, 4}.ext A₂ ⟶ fibUAt.{0, 4}.ext A₁) (_ : HEq g (𝟙 (fibUAt.{0, 4}.ext A₂)))
        (B₁ : fibUAt.{0, 4}.ext A₁ ⟶ fibUAt.{0, 4}.Ty) (B₂ : fibUAt.{0, 4}.ext A₂ ⟶ fibUAt.{0, 4}.Ty)
        (_ : HEq B₁ B₂)
        (hf₁' : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B₁) (hf₂' : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B₂),
        g ≫ fibUAtUnLam B₁ f hf₁' = fibUAtUnLam B₂ f hf₂' := by
      rintro _ _ rfl g hg _ _ hB' _ _
      cases eq_of_heq hg; cases eq_of_heq hB'; exact Category.id_comp _
    exact hfin _ _ (Category.comp_id A) _ hinv _ _ hB hf₁ _
  exact haux_id (cubicalUHomSeq.homOfLe 0 0) cubicalHomOfLe00_eq_id hf

/-- Specialized cubical `funext` at level 0 of `cubicalUHomSeq`. -/
def cubicalUHomSeq_funext_zero {Γ : cSet.{4}}
    {A : Γ ⟶ cubicalUHomSeq[0].Ty} (B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[0].Ty)
    {f g : Γ ⟶ cubicalUHomSeq[0].Tm}
    (hf : f ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B)
    (hg : g ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B)
    (h : Γ ⟶ cubicalUHomSeq[0].Tm)
    (hh : h ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.polyPi 0 0).Pi ((cubicalUHomSeq.idIntro 0).Id
        ((cubicalUHomSeq.polyPi 0 0).unLam B f hf) ((cubicalUHomSeq.polyPi 0 0).unLam B g hg)
        ((cubicalUHomSeq.polyPi 0 0).unLam_tp B f hf) ((cubicalUHomSeq.polyPi 0 0).unLam_tp B g hg))) :
    Γ ⟶ cubicalUHomSeq[0].Tm :=
  cubicalFunextTerm B f g (hf.trans (cubicalPolyPi00_Pi B)) (hg.trans (cubicalPolyPi00_Pi B)) h
    (hh.trans (by
      rw [cubicalPolyPi00_Pi]
      dsimp only [ptwiseIdTy]
      congr 1
      have haux : ∀ (u₁ u₂ v₁ v₂ : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Tm)
          (_ : u₁ = u₂) (_ : v₁ = v₂)
          (hu₁ : u₁ ≫ fibUAt.{0, 4}.tp = B) (hv₁ : v₁ ≫ fibUAt.{0, 4}.tp = B)
          (hu₂ : u₂ ≫ fibUAt.{0, 4}.tp = B) (hv₂ : v₂ ≫ fibUAt.{0, 4}.tp = B),
          fibUAtId u₁ v₁ hu₁ hv₁ = fibUAtId u₂ v₂ hu₂ hv₂ := by
        rintro _ _ _ _ rfl rfl _ _ _ _; rfl
      exact haux _ _ _ _ (cubicalPolyPi00_unLam B f hf) (cubicalPolyPi00_unLam B g hg)
        ((cubicalUHomSeq.polyPi 0 0).unLam_tp B f hf) ((cubicalUHomSeq.polyPi 0 0).unLam_tp B g hg) _ _))

theorem cubicalUHomSeq_funext_zero_tp {Γ : cSet.{4}}
    {A : Γ ⟶ cubicalUHomSeq[0].Ty} (B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[0].Ty)
    {f g : Γ ⟶ cubicalUHomSeq[0].Tm}
    (hf : f ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B)
    (hg : g ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B)
    (h : Γ ⟶ cubicalUHomSeq[0].Tm)
    (hh : h ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.polyPi 0 0).Pi ((cubicalUHomSeq.idIntro 0).Id
        ((cubicalUHomSeq.polyPi 0 0).unLam B f hf) ((cubicalUHomSeq.polyPi 0 0).unLam B g hg)
        ((cubicalUHomSeq.polyPi 0 0).unLam_tp B f hf) ((cubicalUHomSeq.polyPi 0 0).unLam_tp B g hg))) :
    cubicalUHomSeq_funext_zero B hf hg h hh ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.idIntro 0).Id f g hf hg :=
  (cubicalFunextTerm_tp B f g (hf.trans (cubicalPolyPi00_Pi B)) (hg.trans (cubicalPolyPi00_Pi B)) h _).trans
    (by
      have h1 : ∀ (T₁ T₂ : Γ ⟶ fibUAt.{0, 4}.Ty) (_ : T₁ = T₂)
          (hf₁ : f ≫ fibUAt.{0, 4}.tp = T₁) (hg₁ : g ≫ fibUAt.{0, 4}.tp = T₁)
          (hf₂ : f ≫ fibUAt.{0, 4}.tp = T₂) (hg₂ : g ≫ fibUAt.{0, 4}.tp = T₂),
          fibUAtId f g hf₁ hg₁ = fibUAtId f g hf₂ hg₂ := by
        rintro _ _ rfl _ _ _ _; rfl
      exact h1 _ _ (cubicalPolyPi00_Pi B).symm _ _ hf hg)

namespace CubicalFunextCtx

abbrev Γ₀ : cubicalUHomSeq.CObj := cubicalUHomSeq.nilCObj
abbrev A₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0).wkU Γ₀.1

abbrev Γ₁ : cubicalUHomSeq.CObj := Γ₀.snoc (by get_elem_tactic) A₀
abbrev vA₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var A₀
lemma vA₁_tp : vA₁ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ₁.1 :=
  (cubicalUHomSeq[1].var_tp A₀).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _)
abbrev A₁ : Γ₁.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq.el (by get_elem_tactic) vA₁ vA₁_tp

abbrev Γ₁A : cubicalUHomSeq.CObj := Γ₁.snoc (by get_elem_tactic) A₁
abbrev U₁A : Γ₁A.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0).wkU Γ₁A.1
abbrev Bty₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 0 1).Pi U₁A

abbrev Γ₂ : cubicalUHomSeq.CObj := Γ₁.snoc (by get_elem_tactic) Bty₁
abbrev d₂ : Γ₂.1 ⟶ Γ₁.1 := cubicalUHomSeq[1].disp Bty₁
abbrev vB₂ : Γ₂.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var Bty₁
abbrev A₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := d₂ ≫ A₁
abbrev Γ₂A : cubicalUHomSeq.CObj := Γ₂.snoc (by get_elem_tactic) A₂
abbrev U₂A : Γ₂A.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0).wkU Γ₂A.1

lemma vB₂_tp : vB₂ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1).Pi U₂A := by
  have h1 : vB₂ ≫ cubicalUHomSeq[1].tp = d₂ ≫ Bty₁ := cubicalUHomSeq[1].var_tp Bty₁
  have h2 : cubicalUHomSeq[0].substWk d₂ A₁ A₂ rfl ≫ U₁A = U₂A := (cubicalUHomSeq.homSucc 0).comp_wkU _
  rw [h1, ← (cubicalUHomSeq.polyPi 0 1).Pi_comp d₂ A₁ rfl U₁A, h2]

abbrev b₂ : Γ₂A.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 0 1).unLam U₂A vB₂ vB₂_tp
lemma b₂_tp : b₂ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ₂A.1 :=
  (cubicalUHomSeq.polyPi 0 1).unLam_tp U₂A vB₂ vB₂_tp
def B₂ : Γ₂A.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq.el (by get_elem_tactic) b₂ b₂_tp
def PiB₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi B₂

abbrev Γ₃ : cubicalUHomSeq.CObj := Γ₂.snoc (by get_elem_tactic) PiB₂
abbrev d₃ : Γ₃.1 ⟶ Γ₂.1 := cubicalUHomSeq[0].disp PiB₂
abbrev f₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var PiB₂
abbrev PiB₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Ty := d₃ ≫ PiB₂
lemma f₃_tp : f₃ ≫ cubicalUHomSeq[0].tp = PiB₃ := cubicalUHomSeq[0].var_tp PiB₂

abbrev Γ₄ : cubicalUHomSeq.CObj := Γ₃.snoc (by get_elem_tactic) PiB₃
abbrev d₄ : Γ₄.1 ⟶ Γ₃.1 := cubicalUHomSeq[0].disp PiB₃
abbrev f₄ : Γ₄.1 ⟶ cubicalUHomSeq[0].Tm := d₄ ≫ f₃
abbrev g₄ : Γ₄.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var PiB₃
abbrev PiB₄ : Γ₄.1 ⟶ cubicalUHomSeq[0].Ty := d₄ ≫ PiB₃
lemma f₄_tp : f₄ ≫ cubicalUHomSeq[0].tp = PiB₄ := by rw [Category.assoc, f₃_tp]
lemma g₄_tp : g₄ ≫ cubicalUHomSeq[0].tp = PiB₄ := cubicalUHomSeq[0].var_tp PiB₃

abbrev σ₄ : Γ₄.1 ⟶ Γ₂.1 := d₄ ≫ d₃
abbrev A₄ : Γ₄.1 ⟶ cubicalUHomSeq[0].Ty := σ₄ ≫ A₂
abbrev Γ₄A : cubicalUHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) A₄
def B₄ : Γ₄A.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ B₂
lemma PiB₄_eq : PiB₄ = (cubicalUHomSeq.polyPi 0 0).Pi B₄ := by
  have h := (cubicalUHomSeq.polyPi 0 0).Pi_comp σ₄ A₂ rfl B₂
  exact (Category.assoc d₄ d₃ PiB₂).symm.trans h.symm

lemma f₄_tp' : f₄ ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B₄ := f₄_tp.trans PiB₄_eq
lemma g₄_tp' : g₄ ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B₄ := g₄_tp.trans PiB₄_eq

def uf₄ : Γ₄A.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.polyPi 0 0).unLam B₄ f₄ f₄_tp'
def ug₄ : Γ₄A.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.polyPi 0 0).unLam B₄ g₄ g₄_tp'
lemma uf₄_tp : uf₄ ≫ cubicalUHomSeq[0].tp = B₄ := (cubicalUHomSeq.polyPi 0 0).unLam_tp B₄ f₄ f₄_tp'
lemma ug₄_tp : ug₄ ≫ cubicalUHomSeq[0].tp = B₄ := (cubicalUHomSeq.polyPi 0 0).unLam_tp B₄ g₄ g₄_tp'
def IdFG₄ : Γ₄A.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.idIntro 0).Id uf₄ ug₄ uf₄_tp ug₄_tp
def H₄ : Γ₄.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi IdFG₄

abbrev Γ₅ : cubicalUHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) H₄
abbrev d₅ : Γ₅.1 ⟶ Γ₄.1 := cubicalUHomSeq[0].disp H₄
abbrev f₅ : Γ₅.1 ⟶ cubicalUHomSeq[0].Tm := d₅ ≫ f₄
abbrev g₅ : Γ₅.1 ⟶ cubicalUHomSeq[0].Tm := d₅ ≫ g₄
abbrev h₅ : Γ₅.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var H₄
abbrev PiB₅ : Γ₅.1 ⟶ cubicalUHomSeq[0].Ty := d₅ ≫ PiB₄
lemma f₅_tp : f₅ ≫ cubicalUHomSeq[0].tp = PiB₅ := by rw [Category.assoc, f₄_tp]
lemma g₅_tp : g₅ ≫ cubicalUHomSeq[0].tp = PiB₅ := by rw [Category.assoc, g₄_tp]

abbrev A₅ : Γ₅.1 ⟶ cubicalUHomSeq[0].Ty := d₅ ≫ A₄
abbrev Γ₅A : cubicalUHomSeq.CObj := Γ₅.snoc (by get_elem_tactic) A₅
def B₅ : Γ₅A.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq[0].substWk d₅ A₄ A₅ rfl ≫ B₄
lemma PiB₅_eq : PiB₅ = (cubicalUHomSeq.polyPi 0 0).Pi B₅ := by
  rw [PiB₅, PiB₄_eq, ← (cubicalUHomSeq.polyPi 0 0).Pi_comp d₅ A₄ rfl B₄]
  rfl

lemma f₅_tp' : f₅ ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B₅ := f₅_tp.trans PiB₅_eq
lemma g₅_tp' : g₅ ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B₅ := g₅_tp.trans PiB₅_eq

lemma h₅_tp' :
    h₅ ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.polyPi 0 0).Pi ((cubicalUHomSeq.idIntro 0).Id
        ((cubicalUHomSeq.polyPi 0 0).unLam B₅ f₅ f₅_tp')
        ((cubicalUHomSeq.polyPi 0 0).unLam B₅ g₅ g₅_tp')
        ((cubicalUHomSeq.polyPi 0 0).unLam_tp B₅ f₅ f₅_tp')
        ((cubicalUHomSeq.polyPi 0 0).unLam_tp B₅ g₅ g₅_tp')) := by
  have h1 : h₅ ≫ cubicalUHomSeq[0].tp = d₅ ≫ H₄ := cubicalUHomSeq[0].var_tp H₄
  rw [h1, H₄, ← (cubicalUHomSeq.polyPi 0 0).Pi_comp d₅ A₄ rfl IdFG₄]
  congr 1
  dsimp only [IdFG₄]
  refine ((cubicalUHomSeq.idIntro 0).Id_comp (cubicalUHomSeq[0].substWk d₅ A₄ A₅ rfl) uf₄ ug₄ uf₄_tp ug₄_tp).symm.trans ?_
  have huf : cubicalUHomSeq[0].substWk d₅ A₄ A₅ rfl ≫ uf₄ = (cubicalUHomSeq.polyPi 0 0).unLam B₅ f₅ f₅_tp' :=
    ((cubicalUHomSeq.polyPi 0 0).unLam_comp d₅ rfl f₄ f₄_tp').symm
  have hug : cubicalUHomSeq[0].substWk d₅ A₄ A₅ rfl ≫ ug₄ = (cubicalUHomSeq.polyPi 0 0).unLam B₅ g₅ g₅_tp' :=
    ((cubicalUHomSeq.polyPi 0 0).unLam_comp d₅ rfl g₄ g₄_tp').symm
  congr 1

abbrev K₅ : Γ₅.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.idIntro 0).Id f₅ g₅ f₅_tp g₅_tp

def fe₅ : Γ₅.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalUHomSeq_funext_zero B₅ f₅_tp' g₅_tp' h₅ h₅_tp'

theorem fe₅_tp : fe₅ ≫ cubicalUHomSeq[0].tp = K₅ := by
  dsimp only [fe₅]
  have h := cubicalUHomSeq_funext_zero_tp B₅ f₅_tp' g₅_tp' h₅ h₅_tp'
  rw [h]
  dsimp only [K₅]
  congr 1
  exact PiB₅_eq.symm

abbrev T₄ : Γ₄.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi K₅
abbrev T₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi T₄
abbrev T₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi T₃
abbrev T₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 0).Pi T₂
abbrev T₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi T₁

abbrev w₄ : Γ₄.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.polyPi 0 0).lam K₅ fe₅ fe₅_tp
abbrev w₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.polyPi 0 0).lam T₄ w₄ ((cubicalUHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.polyPi 0 0).lam T₃ w₃ ((cubicalUHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 1 0).lam T₂ w₂ ((cubicalUHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 1 1).lam T₁ w₁ ((cubicalUHomSeq.polyPi 1 0).lam_tp ..)

theorem w₀_tp : w₀ ≫ cubicalUHomSeq[1].tp = T₀ :=
  (cubicalUHomSeq.polyPi 1 1).lam_tp ..

end CubicalFunextCtx

/-- Closed semantic witness in `Cubical.cubicalUHomSeq` for `cubicalFunextExpr`. -/
def cubicalFunextWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  CubicalFunextCtx.w₀

theorem cubicalFunextWitness_tp : cubicalFunextWitness ≫ cubicalUHomSeq[1].tp = CubicalFunextCtx.T₀ :=
  CubicalFunextCtx.w₀_tp

private lemma cubical_app_disp_var_eq_unLam
    {U V W : Model.UnstructuredUniverse cSet.{4}}
    (P : PolymorphicPi U V W) {Γ : cSet.{4}} {A : Γ ⟶ U.Ty} (B : U.ext A ⟶ V.Ty)
    (f : Γ ⟶ W.Tm) (hf : f ≫ W.tp = P.Pi B) :
    P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B) (U.disp A ≫ f)
      ((Category.assoc _ _ _).trans ((congrArg (U.disp A ≫ ·) hf).trans (P.Pi_comp (U.disp A) A rfl B).symm))
      (U.var A) (U.var_tp A) = P.unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [P.unLam_comp (U.disp A) rfl f hf, ← Category.assoc]
  have hsec : U.sec (U.disp A ≫ A) (U.var A) (U.var_tp A) ≫ U.substWk (U.disp A) A (U.disp A ≫ A) rfl = 𝟙 (U.ext A) := by
    apply (U.disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
  rw [hsec, Category.id_comp]

private lemma cubical_app_disp_var_eq_unLam_wkU
    {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (f : Γ ⟶ cubicalUHomSeq[1].Tm)
    (hf : f ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1).Pi ((cubicalUHomSeq.homSucc 0).wkU (cubicalUHomSeq[0].ext A))) :
    (cubicalUHomSeq.polyPi 0 1).app
      ((cubicalUHomSeq.homSucc 0).wkU (cubicalUHomSeq[0].ext (cubicalUHomSeq[0].disp A ≫ A)))
      (cubicalUHomSeq[0].disp A ≫ f)
      ((Category.assoc _ _ _).trans
        ((congrArg (cubicalUHomSeq[0].disp A ≫ ·) hf).trans
          (((cubicalUHomSeq.polyPi 0 1).Pi_comp (cubicalUHomSeq[0].disp A) A rfl _).symm.trans
            (congrArg (cubicalUHomSeq.polyPi 0 1).Pi ((cubicalUHomSeq.homSucc 0).comp_wkU _)))))
      (cubicalUHomSeq[0].var A) (cubicalUHomSeq[0].var_tp A) =
    (cubicalUHomSeq.polyPi 0 1).unLam ((cubicalUHomSeq.homSucc 0).wkU (cubicalUHomSeq[0].ext A)) f hf := by
  have h1 := cubical_app_disp_var_eq_unLam (cubicalUHomSeq.polyPi 0 1)
    ((cubicalUHomSeq.homSucc 0).wkU (cubicalUHomSeq[0].ext A)) f hf
  have hB : cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A) A (cubicalUHomSeq[0].disp A ≫ A) rfl ≫
      (cubicalUHomSeq.homSucc 0).wkU (cubicalUHomSeq[0].ext A) =
      (cubicalUHomSeq.homSucc 0).wkU (cubicalUHomSeq[0].ext (cubicalUHomSeq[0].disp A ≫ A)) :=
    (cubicalUHomSeq.homSucc 0).comp_wkU _
  refine Eq.trans ?_ h1
  dsimp only [PolymorphicPi.app]
  congr 1

private lemma cubical_mem_ofTerm_bvar_zero {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l : Nat} (llen : l < cubicalUHomSeq.length + 1) (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) :
    cubicalUHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change cubicalUHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp [UHomSeq.ExtSeq.var]

private lemma cubical_mem_ofTerm_bvar_succ {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l l' n : Nat} {llen : l < cubicalUHomSeq.length + 1}
    (llen' : l' < cubicalUHomSeq.length + 1) (A : Γ.1 ⟶ cubicalUHomSeq[l'].Ty)
    {v : Γ.1 ⟶ cubicalUHomSeq[l].Tm} (hv : v ∈ I.ofTerm Γ l (.bvar n) llen) :
    cubicalUHomSeq[l'].disp A ≫ v ∈ I.ofTerm (Γ.snoc llen' A) l (.bvar (n + 1)) llen := by
  change cubicalUHomSeq[l'].disp A ≫ v ∈ (Γ.2.snoc llen' A).var llen (n + 1)
  change v ∈ Γ.2.var llen n at hv
  simp only [UHomSeq.ExtSeq.var, Part.bind_eq_bind, Part.pure_eq_some, Part.mem_bind_iff,
    Part.mem_some_iff]
  exact ⟨v, hv, rfl⟩

private lemma cubical_comp_vA₁_tp {Δ : cSet.{4}} (σ : Δ ⟶ CubicalFunextCtx.Γ₁.1) :
    (σ ≫ CubicalFunextCtx.vA₁) ≫ cubicalUHomSeq[0 + 1].tp = (cubicalUHomSeq.homSucc 0).wkU Δ := by
  change (σ ≫ CubicalFunextCtx.vA₁) ≫ cubicalUHomSeq[1].tp = _
  rw [Category.assoc, CubicalFunextCtx.vA₁_tp, UHom.comp_wkU]

private lemma cubical_comp_A₁ {Δ : cSet.{4}} (σ : Δ ⟶ CubicalFunextCtx.Γ₁.1) :
    σ ≫ CubicalFunextCtx.A₁ = cubicalUHomSeq.el (by get_elem_tactic) (σ ≫ CubicalFunextCtx.vA₁) (cubical_comp_vA₁_tp σ) :=
  cubicalUHomSeq.comp_el (by get_elem_tactic) σ CubicalFunextCtx.vA₁ CubicalFunextCtx.vA₁_tp

private lemma cubical_mem_ofType_el_bvar {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {n : Nat} {σ : Γ.1 ⟶ CubicalFunextCtx.Γ₁.1}
    (hv : σ ≫ CubicalFunextCtx.vA₁ ∈ I.ofTerm Γ 1 (.bvar n)) :
    σ ≫ CubicalFunextCtx.A₁ ∈ I.ofType Γ 0 (.el (.bvar n)) :=
  I.mem_ofType_el.2 ⟨by get_elem_tactic, σ ≫ CubicalFunextCtx.vA₁, hv, cubical_comp_vA₁_tp σ, cubical_comp_A₁ σ⟩

private lemma cubical_cast_CSb {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Δ Γ : cubicalUHomSeq.CObj} {σ₁ σ₂ : Δ.1 ⟶ Γ.1} (heq : σ₁ = σ₂) (h : I.CSb Δ Γ σ₁ false)
    {sb : Nat → SynthLean.Expr χ} (hsb : h.toSb = sb) :
    ∃ h' : I.CSb Δ Γ σ₂ false, h'.toSb = sb := by
  cases heq; exact ⟨h, hsb⟩

private lemma cubical_substCons_disp_var_eq_substWk {U : Model.UnstructuredUniverse cSet.{4}}
    {Γ : cSet.{4}} (A : Γ ⟶ U.Ty) :
    U.substCons (U.disp (U.disp A ≫ A) ≫ U.disp A) A (U.var (U.disp A ≫ A))
      (by rw [U.var_tp, Category.assoc]) =
    U.substWk (U.disp A) A (U.disp A ≫ A) rfl := by
  apply (U.disp_pullback A).hom_ext
  · rw [substCons_var, substWk_var]
  · rw [substCons_disp, substWk_disp]

private lemma cubical_CSb_substWk_disp {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l : Nat} (llen : l < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) :
    ∃ hsb : I.CSb ((Γ.snoc llen A).snoc llen (cubicalUHomSeq[l].disp A ≫ A))
      (Γ.snoc llen A)
      (cubicalUHomSeq[l].substWk (cubicalUHomSeq[l].disp A) A (cubicalUHomSeq[l].disp A ≫ A) rfl) false,
      hsb.toSb = SynthLean.Expr.snoc (SynthLean.Expr.comp SynthLean.Expr.wk SynthLean.Expr.wk) (.bvar 0) := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) llen A false
  let hwk2 := Interpretation.CSb.comp
    (Interpretation.CSb.wk llen (cubicalUHomSeq[l].disp A ≫ A) false) hwk
  have hv0 : cubicalUHomSeq[l].var (cubicalUHomSeq[l].disp A ≫ A) ∈
      I.ofTerm ((Γ.snoc llen A).snoc llen (cubicalUHomSeq[l].disp A ≫ A)) l (.bvar 0) llen := by
    change cubicalUHomSeq[l].var (cubicalUHomSeq[l].disp A ≫ A) ∈
      (((Γ.snoc llen A).2).snoc llen (cubicalUHomSeq[l].disp A ≫ A)).var llen 0
    simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
    exact ⟨⟨rfl, trivial⟩, rfl⟩
  let hsn := Interpretation.CSb.snoc' hwk2 llen A (.bvar 0)
    (fun _ => ⟨0, rfl⟩) ((cubicalUHomSeq[l].var_tp (cubicalUHomSeq[l].disp A ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  exact cubical_cast_CSb I (cubical_substCons_disp_var_eq_substWk A) hsn rfl

private lemma cubical_B₄_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq) :
    CubicalFunextCtx.B₄ ∈ I.ofType CubicalFunextCtx.Γ₄A 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) := by
  open CubicalFunextCtx in
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hvB₃ : d₃ ≫ vB₂ ∈ I.ofTerm Γ₃ 1 (.bvar 1) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₂ hvB₂
  have hvB₄ : σ₄ ≫ vB₂ ∈ I.ofTerm Γ₄ 1 (.bvar 2) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hvB₃
  have hvB₄A : cubicalUHomSeq[0].disp A₄ ≫ σ₄ ≫ vB₂ ∈ I.ofTerm Γ₄A 1 (.bvar 3) :=
    cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) A₄ hvB₄
  have ha₄A : cubicalUHomSeq[0].var A₄ ∈ I.ofTerm Γ₄A 0 (.bvar 0) :=
    cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) A₄
  have hσvB : (σ₄ ≫ vB₂) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.polyPi 0 1).Pi ((cubicalUHomSeq.homSucc 0).wkU Γ₄A.1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (σ₄ ≫ ·) vB₂_tp).trans
        (((cubicalUHomSeq.polyPi 0 1).Pi_comp σ₄ A₂ rfl U₂A).symm.trans
          (congrArg (cubicalUHomSeq.polyPi 0 1).Pi ((cubicalUHomSeq.homSucc 0).comp_wkU _))))
  have hb₄_eq : cubicalUHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ b₂ =
      (cubicalUHomSeq.polyPi 0 1).unLam ((cubicalUHomSeq.homSucc 0).wkU Γ₄A.1) (σ₄ ≫ vB₂) hσvB := by
    have h := ((cubicalUHomSeq.polyPi 0 1).unLam_comp σ₄ rfl vB₂ vB₂_tp).symm
    have hB : cubicalUHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ U₂A = (cubicalUHomSeq.homSucc 0).wkU Γ₄A.1 :=
      (cubicalUHomSeq.homSucc 0).comp_wkU _
    refine h.trans ?_
    cases hB
    rfl
  have hb₄ : cubicalUHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ b₂ ∈
      I.ofTerm Γ₄A 1 (.app 0 (.univ 0) (.bvar 3) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp A₄ ≫ σ₄ ≫ vB₂, hvB₄A,
      cubicalUHomSeq[0].var A₄, ha₄A, cubicalUHomSeq[0].disp A₄ ≫ A₄, cubicalUHomSeq[0].var_tp A₄,
      (cubicalUHomSeq.homSucc 0).wkU _, I.mem_ofType_univ.2 ⟨rfl, rfl⟩,
      (Category.assoc _ _ _).trans
        ((congrArg (cubicalUHomSeq[0].disp A₄ ≫ ·) hσvB).trans
          (((cubicalUHomSeq.polyPi 0 1).Pi_comp (cubicalUHomSeq[0].disp A₄) A₄ rfl _).symm.trans
            (congrArg (cubicalUHomSeq.polyPi 0 1).Pi ((cubicalUHomSeq.homSucc 0).comp_wkU _)))),
      hb₄_eq.trans (cubical_app_disp_var_eq_unLam_wkU (σ₄ ≫ vB₂) hσvB).symm⟩
  refine I.mem_ofType_el.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ b₂, hb₄,
    (Category.assoc _ _ _).trans
      ((congrArg (cubicalUHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ ·) b₂_tp).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _)),
    ?_⟩
  dsimp only [B₄, B₂]
  exact cubicalUHomSeq.comp_el (by get_elem_tactic) (cubicalUHomSeq[0].substWk σ₄ A₂ A₄ rfl) b₂ b₂_tp

private lemma cubical_H₄_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq) :
    CubicalFunextCtx.H₄ ∈ I.ofType CubicalFunextCtx.Γ₄ 0
      (.pi 0 0 (.el (.bvar 3))
        (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
          (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
          (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)))) := by
  open CubicalFunextCtx in
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hv₂ : d₂ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) Bty₁ hv₁
  have hv₃ : (d₃ ≫ d₂) ≫ vA₁ ∈ I.ofTerm Γ₃ 1 (.bvar 2) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₂ hv₂
  have hv₄ : (σ₄ ≫ d₂) ≫ vA₁ ∈ I.ofTerm Γ₄ 1 (.bvar 3) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hv₃
  have hA₄ : A₄ ∈ I.ofType Γ₄ 0 (.el (.bvar 3)) := cubical_mem_ofType_el_bvar I hv₄
  have hB₄ : B₄ ∈ I.ofType Γ₄A 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) := cubical_B₄_mem_ofType I
  have hB₄_wk : cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A₄) A₄ (cubicalUHomSeq[0].disp A₄ ≫ A₄) rfl ≫ B₄ ∈
      I.ofType (Γ₄A.snoc (by get_elem_tactic) (cubicalUHomSeq[0].disp A₄ ≫ A₄)) 0
        (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) := by
    obtain ⟨hsb, hsb_eq⟩ := cubical_CSb_substWk_disp I (l := 0) (by get_elem_tactic) A₄
    have h := (I.mem_ofType_ofTerm_subst (by get_elem_tactic) hsb hsb_eq).1 hB₄
    have he : SynthLean.Expr.subst
        (SynthLean.Expr.snoc (SynthLean.Expr.comp SynthLean.Expr.wk SynthLean.Expr.wk) (.bvar 0))
        (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) =
        (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0)) : SynthLean.Expr χ) := rfl
    rwa [he] at h
  have hf₃ : f₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₂
  have hf₄ : f₄ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hf₃
  have hg₄ : g₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₃
  have hf₄A : cubicalUHomSeq[0].disp A₄ ≫ f₄ ∈ I.ofTerm Γ₄A 0 (.bvar 2) :=
    cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) A₄ hf₄
  have hg₄A : cubicalUHomSeq[0].disp A₄ ≫ g₄ ∈ I.ofTerm Γ₄A 0 (.bvar 1) :=
    cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) A₄ hg₄
  have ha₄A : cubicalUHomSeq[0].var A₄ ∈ I.ofTerm Γ₄A 0 (.bvar 0) :=
    cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) A₄
  have huf₄ : uf₄ ∈ I.ofTerm Γ₄A 0 (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp A₄ ≫ f₄, hf₄A,
      cubicalUHomSeq[0].var A₄, ha₄A, cubicalUHomSeq[0].disp A₄ ≫ A₄, cubicalUHomSeq[0].var_tp A₄,
      cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A₄) A₄ (cubicalUHomSeq[0].disp A₄ ≫ A₄) rfl ≫ B₄, hB₄_wk,
      (Category.assoc _ _ _).trans
        ((congrArg (cubicalUHomSeq[0].disp A₄ ≫ ·) f₄_tp').trans
          ((cubicalUHomSeq.polyPi 0 0).Pi_comp (cubicalUHomSeq[0].disp A₄) A₄ rfl B₄).symm),
      (cubical_app_disp_var_eq_unLam (cubicalUHomSeq.polyPi 0 0) B₄ f₄ f₄_tp').symm⟩
  have hug₄ : ug₄ ∈ I.ofTerm Γ₄A 0 (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp A₄ ≫ g₄, hg₄A,
      cubicalUHomSeq[0].var A₄, ha₄A, cubicalUHomSeq[0].disp A₄ ≫ A₄, cubicalUHomSeq[0].var_tp A₄,
      cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A₄) A₄ (cubicalUHomSeq[0].disp A₄ ≫ A₄) rfl ≫ B₄, hB₄_wk,
      (Category.assoc _ _ _).trans
        ((congrArg (cubicalUHomSeq[0].disp A₄ ≫ ·) g₄_tp').trans
          ((cubicalUHomSeq.polyPi 0 0).Pi_comp (cubicalUHomSeq[0].disp A₄) A₄ rfl B₄).symm),
      (cubical_app_disp_var_eq_unLam (cubicalUHomSeq.polyPi 0 0) B₄ g₄ g₄_tp').symm⟩
  have hIdFG₄ : IdFG₄ ∈ I.ofType Γ₄A 0
      (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
        (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
        (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_Id.2 ⟨B₄, hB₄, uf₄, huf₄, ug₄, hug₄, uf₄_tp, ug₄_tp, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A₄, hA₄, IdFG₄, hIdFG₄, rfl⟩

/-- `CubicalFunextCtx.T₀` is the semantic interpretation of `cubicalFunextExpr` under any
    interpretation into `Cubical.cubicalUHomSeq`. -/
theorem cubicalFunextT₀_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq) :
    CubicalFunextCtx.T₀ ∈ I.ofType cubicalUHomSeq.nilCObj 1 (cubicalFunextExpr χ) := by
  open CubicalFunextCtx in
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₁, hv₁, vA₁_tp, rfl⟩
  have hU₁A : U₁A ∈ I.ofType Γ₁A 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, U₁A, hU₁A, rfl⟩
  have hv₂ : d₂ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) Bty₁ hv₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) := cubical_mem_ofType_el_bvar I hv₂
  have hvB₂A : cubicalUHomSeq[0].disp A₂ ≫ vB₂ ∈ I.ofTerm Γ₂A 1 (.bvar 1) :=
    cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) A₂ hvB₂
  have ha₂A : cubicalUHomSeq[0].var A₂ ∈ I.ofTerm Γ₂A 0 (.bvar 0) :=
    cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) A₂
  have hb₂ : b₂ ∈ I.ofTerm Γ₂A 1 (.app 0 (.univ 0) (.bvar 1) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp A₂ ≫ vB₂, hvB₂A,
      cubicalUHomSeq[0].var A₂, ha₂A, cubicalUHomSeq[0].disp A₂ ≫ A₂, cubicalUHomSeq[0].var_tp A₂,
      (cubicalUHomSeq.homSucc 0).wkU _, I.mem_ofType_univ.2 ⟨rfl, rfl⟩,
      (Category.assoc _ _ _).trans
        ((congrArg (cubicalUHomSeq[0].disp A₂ ≫ ·) vB₂_tp).trans
          (((cubicalUHomSeq.polyPi 0 1).Pi_comp (cubicalUHomSeq[0].disp A₂) A₂ rfl U₂A).symm.trans
            (congrArg (cubicalUHomSeq.polyPi 0 1).Pi ((cubicalUHomSeq.homSucc 0).comp_wkU _)))),
      (cubical_app_disp_var_eq_unLam_wkU vB₂ vB₂_tp).symm⟩
  have hB₂ : B₂ ∈ I.ofType Γ₂A 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, b₂, hb₂, b₂_tp, rfl⟩
  have hPiB₂ : PiB₂ ∈ I.ofType Γ₂ 0
      (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) :=
    I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, B₂, hB₂, rfl⟩
  have hPiB₃ : PiB₃ ∈ I.ofType Γ₃ 0
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₂) hPiB₂
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hPiB₄ : PiB₄ ∈ I.ofType Γ₄ 0
      (.pi 0 0 (.el (.bvar 3)) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₃) hPiB₃
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 3)) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hH₄ := cubical_H₄_mem_ofType I
  have hPiB₅ : PiB₅ ∈ I.ofType Γ₅ 0
      (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := H₄) hPiB₄
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 3)) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hf₃ : f₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₂
  have hf₄ : f₄ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hf₃
  have hg₄ : g₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := cubical_mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₃
  have hf₅ : f₅ ∈ I.ofTerm Γ₅ 0 (.bvar 2) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) H₄ hf₄
  have hg₅ : g₅ ∈ I.ofTerm Γ₅ 0 (.bvar 1) := cubical_mem_ofTerm_bvar_succ I (by get_elem_tactic) H₄ hg₄
  have hK₅ : K₅ ∈ I.ofType Γ₅ 0
      (.Id (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0)))) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨PiB₅, hPiB₅, f₅, hf₅, g₅, hg₅, f₅_tp, g₅_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, T₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, T₂, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, PiB₂, hPiB₂, T₃, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, PiB₃, hPiB₃, T₄, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, H₄, hH₄, K₅, hK₅, rfl⟩

end

end Cubical
