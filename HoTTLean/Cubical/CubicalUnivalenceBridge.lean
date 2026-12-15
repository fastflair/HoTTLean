module

public import HoTTLean.Cubical.CubicalFunextBridge
public import HoTTLean.Cubical.CubicalUnivalenceWitness

/-!
# Closed Semantic Witness & Syntactic Bridge for Untruncated Univalence in `cubicalUHomSeq`

Constructs the closed level-1 morphism
`cubicalUaWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm`
inhabiting `CubicalUaCtx.T₀`, together with the `Interpretation.ofType` bridge
`cubicalUaT₀_mem_ofType` proving that `CubicalUaCtx.T₀` is the exact
semantic interpretation of untruncated univalence
`∀ (A B : Type 0), Equiv₀ A B → Identity (Type 0) A B`
in `Cubical.cubicalUHomSeq`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency true

/-! ## 1. Naturality of `cubicalEquivOfSemanticEquiv` -/

private theorem equivToFibSw_path_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (fe : FiberElem (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam (famMapOfSemanticFn A B γ f) g b) :
    HEq (swanToPath (equivToFibSw A B γ f g b fe)).1 fe.path :=
  cast_heq _ _

private theorem equivToFibSw_cof_eq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (fe : FiberElem (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam (famMapOfSemanticFn A B γ f) g b) :
    (equivToFibSw A B γ f g b fe).1.2 = Face.bot := rfl

private theorem equivOfFib_val_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (x : ((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f g b)).down.fam.fiber (𝟙 J)) :
    HEq (equivOfFib A B γ f g b x).val x.1 :=
  cast_heq _ _

private theorem equivOfFib_path_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (x : ((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f g b)).down.fam.fiber (𝟙 J)) :
    HEq (equivOfFib A B γ f g b x).path
        (swanToPath (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f g b) x)).1 :=
  cast_heq _ _

private theorem equivFibId_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {J : CubeCat} {q₁ q₂ : _} (hq : q₁ = q₂)
    (s₁ : ((fibUAtEquivFibIdTy A B).app (op J) q₁).down.fam.fiber (𝟙 J))
    (s₂ : ((fibUAtEquivFibIdTy A B).app (op J) q₂).down.fam.fiber (𝟙 J))
    (hp : HEq (swanToPath s₁).1 (swanToPath s₂).1) (hc : s₁.1.2 = s₂.1.2) : HEq s₁ s₂ := by
  subst hq; exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hc))

private theorem equivFibId_swanToPath_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {J : CubeCat} {q₁ q₂ : _} (hq : q₁ = q₂)
    (s₁ : ((fibUAtEquivFibIdTy A B).app (op J) q₁).down.fam.fiber (𝟙 J))
    (s₂ : ((fibUAtEquivFibIdTy A B).app (op J) q₂).down.fam.fiber (𝟙 J))
    (hs : HEq s₁ s₂) : HEq (swanToPath s₁).1 (swanToPath s₂).1 := by
  subst hq; cases eq_of_heq hs; rfl

private theorem fibUAtSigPiContr_restr_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    {B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty}
    (F : fibUAt.{0, 4}.ext B ⟶ fibUAt.{0, 4}.Ty)
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (hP : P = fibUAtPi (fibUAtIsContr F))
    {I K J : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (p : ((fibUAtSig P).app (op I) γ).down.fam.fiber (𝟙 I))
    (p' : ((fibUAtSig P).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (hp : HEq (((fibUAtSig P).app (op I) γ).down.fam.restr σ (𝟙 I) p) p')
    (g : J ⟶ K)
    (b₁ : (B.app (op I) ⟨γ, p.1⟩).down.fam.fiber (g ≫ σ))
    (b₂ : (B.app (op K) ⟨Γ.map σ.op γ, p'.1⟩).down.fam.fiber g)
    (hb : HEq b₁ b₂) :
    HEq (fibUAtSigPiContr F γ (cast (congrArg (fun Q => ((fibUAtSig Q).app (op I) γ).down.fam.fiber (𝟙 I)) hP) p) (g ≫ σ)
          (cast (congrArg (fun a => (B.app (op I) ⟨γ, a⟩).down.fam.fiber (g ≫ σ)) (by subst hP; rfl)) b₁))
        (fibUAtSigPiContr F (Γ.map σ.op γ) (cast (congrArg (fun Q => ((fibUAtSig Q).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K)) hP) p') g
          (cast (congrArg (fun a => (B.app (op K) ⟨Γ.map σ.op γ, a⟩).down.fam.fiber g) (by subst hP; rfl)) b₂)) := by
  subst hP
  dsimp only [cast_eq]
  have hp1 : HEq ((A.app (op I) γ).down.fam.restr σ (𝟙 I) p.1) p'.1 :=
    (fibUAtSig_fst_heq (fibUAtPi (fibUAtIsContr F)) σ γ p p' hp.symm).symm
  have hp2 : HEq (((fibUAtPi (fibUAtIsContr F)).app (op I) ⟨γ, p.1⟩).down.fam.restr σ (𝟙 I)
        (fibUAtSigSndAt (fibUAtPi (fibUAtIsContr F)) γ p))
      (fibUAtSigSndAt (fibUAtPi (fibUAtIsContr F)) (Γ.map σ.op γ) p') :=
    (fibUAtSig_sndAt_heq (fibUAtPi (fibUAtIsContr F)) σ γ p p' hp.symm).symm
  have hγp : (fibUAt.{0, 4}.ext A).map σ.op ⟨γ, p.1⟩ = ⟨Γ.map σ.op γ, p'.1⟩ :=
    Sigma.ext rfl ((cast_heq _ _).trans hp1)
  have hp2' : HEq (((fibUAtPi (fibUAtIsContr F)).app (op I) ⟨γ, p.1⟩).down.fam.restr σ (𝟙 I)
        (fibUAtSigSndAt (fibUAtPi (fibUAtIsContr F)) γ p))
      (cast (congrArg (fun q => ((fibUAtPi (fibUAtIsContr F)).app (op K) q).down.fam.fiber (𝟙 K)) hγp.symm)
        (fibUAtSigSndAt (fibUAtPi (fibUAtIsContr F)) (Γ.map σ.op γ) p')) :=
    hp2.trans (cast_heq _ _).symm
  have h1 := fibUAtPi_restr_eval_heq (fibUAtIsContr F) σ (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I))
    (fibUAtSigSndAt (fibUAtPi (fibUAtIsContr F)) γ p) _ hp2' g b₁
    (cast (congrArg (fun q => (B.app (op K) q).down.fam.fiber g) hγp.symm) b₂)
    (hb.trans (cast_heq _ _).symm)
  have h2 : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext A).obj (op K)) (_ : q₁ = q₂)
      (u₁ : ((fibUAtPi (fibUAtIsContr F)).app (op K) q₁).down.fam.fiber (𝟙 K))
      (u₂ : ((fibUAtPi (fibUAtIsContr F)).app (op K) q₂).down.fam.fiber (𝟙 K)) (_ : HEq u₁ u₂)
      (y₁ : (B.app (op K) q₁).down.fam.fiber g) (y₂ : (B.app (op K) q₂).down.fam.fiber g) (_ : HEq y₁ y₂),
      HEq (u₁.1 g y₁) (u₂.1 g y₂) := by
    rintro _ _ rfl _ _ hu _ _ hy; cases eq_of_heq hu; cases eq_of_heq hy; rfl
  have h3 := h1.trans (h2 _ _ hγp _ _ (cast_heq _ _) _ _ (cast_heq _ _))
  have hpt : fibUAtExtPt (A := B) (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) (g ≫ σ) b₁ =
      fibUAtExtPt (A := B) (⟨Γ.map σ.op γ, p'.1⟩ : (fibUAt.{0, 4}.ext A).obj (op K)) g b₂ := by
    dsimp only [fibUAtExtPt]
    refine Sigma.ext ?_ ((cast_heq _ _).trans (hb.trans (cast_heq _ _).symm))
    have hmc : (fibUAt.{0, 4}.ext A).map (g ≫ σ).op ⟨γ, p.1⟩ =
        (fibUAt.{0, 4}.ext A).map g.op ((fibUAt.{0, 4}.ext A).map σ.op ⟨γ, p.1⟩) :=
      ConcreteCategory.congr_hom ((fibUAt.{0, 4}.ext A).map_comp σ.op g.op) ⟨γ, p.1⟩
    exact hmc.trans (congrArg ((fibUAt.{0, 4}.ext A).map g.op) hγp)
  have haux : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext B).obj (op J)) (_ : q₁ = q₂)
      (ic₁ : ((fibUAtIsContr F).app (op J) q₁).down.fam.fiber (𝟙 J))
      (ic₂ : ((fibUAtIsContr F).app (op J) q₂).down.fam.fiber (𝟙 J)),
      HEq ic₁ ic₂ → HEq (contrStructOfSemanticIsContr F q₁ ic₁) (contrStructOfSemanticIsContr F q₂ ic₂) := by
    rintro _ _ rfl _ _ hic; cases eq_of_heq hic; rfl
  exact haux _ _ hpt _ _ h3

private theorem famMapOfSemanticFn_pull {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I K : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (f' : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (hf : HEq (((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.restr σ (𝟙 I) f) f') :
    HEq ((famMapOfSemanticFn A B γ f).pull σ) (famMapOfSemanticFn A B (Γ.map σ.op γ) f') := by
  have hA' : (A.app (op K) (Γ.map σ.op γ)).down = (A.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
  have hB' : (B.app (op K) (Γ.map σ.op γ)).down = (B.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ.op) γ)
  have hfm : ∀ {X₁ X₂ Y₁ Y₂ : HSFam.{0} K} (_ : X₁ = X₂) (_ : Y₁ = Y₂)
      (m₁ : FamMap X₁ Y₁) (m₂ : FamMap X₂ Y₂),
      (∀ {J : CubeCat} (g : J ⟶ K) (a₁ : X₁.fiber g) (a₂ : X₂.fiber g), HEq a₁ a₂ → HEq (m₁.map g a₁) (m₂.map g a₂)) →
      HEq m₁ m₂ := by
    rintro _ _ _ _ rfl rfl ⟨m1, _⟩ ⟨m2, _⟩ hm
    have : @m1 = @m2 := by funext J g a; exact eq_of_heq (hm g a a HEq.rfl)
    subst this; rfl
  refine hfm (congrArg FibFam.fam hA'.symm) (congrArg FibFam.fam hB'.symm)
    ((famMapOfSemanticFn A B γ f).pull σ) (famMapOfSemanticFn A B (Γ.map σ.op γ) f') fun {J} g a₁ a₂ ha => ?_
  dsimp only [FamMap.pull, famMapOfSemanticFn]
  exact (cast_heq _ _).trans ((fibUAtPi_restr_eval_heq (fibUAt.{0, 4}.disp A ≫ B) σ γ f f' hf g a₁ a₂ ha).trans (cast_heq _ _).symm)

private theorem fibUAtSigMk_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (F : Γ ⟶ fibUAt.{0, 4}.Ty) (hF : F = fibUAtSig P) {J : CubeCat}
    {p₁ p₂ : Γ.obj (op J)} (hp : p₁ = p₂)
    (a₁ : (A.app (op J) p₁).down.fam.fiber (𝟙 J)) (a₂ : (A.app (op J) p₂).down.fam.fiber (𝟙 J)) (ha : HEq a₁ a₂)
    (s₁ : (P.app (op J) ⟨p₁, a₁⟩).down.fam.fiber (𝟙 J)) (s₂ : (P.app (op J) ⟨p₂, a₂⟩).down.fam.fiber (𝟙 J))
    (hs : HEq s₁ s₂) :
    HEq (cast (congrArg (fun Q => (Q.app (op J) p₁).down.fam.fiber (𝟙 J)) hF.symm) (fibUAtSigMk P p₁ a₁ s₁))
        (cast (congrArg (fun Q => (Q.app (op J) p₂).down.fam.fiber (𝟙 J)) hF.symm) (fibUAtSigMk P p₂ a₂ s₂)) := by
  subst hF; subst hp; cases eq_of_heq ha; cases eq_of_heq hs; rfl

private theorem fibUAtExtPt_pull {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    {B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty}
    {I K J : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (f : (A.app (op I) γ).down.fam.fiber (𝟙 I))
    (f' : (A.app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (hf : HEq ((A.app (op I) γ).down.fam.restr σ (𝟙 I) f) f')
    (g : J ⟶ K)
    (b₁ : (B.app (op I) ⟨γ, f⟩).down.fam.fiber (g ≫ σ))
    (b₂ : (B.app (op K) ⟨Γ.map σ.op γ, f'⟩).down.fam.fiber g) (hb : HEq b₁ b₂) :
    fibUAtExtPt (A := B) (⟨γ, f⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) (g ≫ σ) b₁ =
      fibUAtExtPt (A := B) (⟨Γ.map σ.op γ, f'⟩ : (fibUAt.{0, 4}.ext A).obj (op K)) g b₂ := by
  dsimp only [fibUAtExtPt]
  have hγf : (fibUAt.{0, 4}.ext A).map σ.op ⟨γ, f⟩ = ⟨Γ.map σ.op γ, f'⟩ :=
    Sigma.ext rfl ((cast_heq _ _).trans hf)
  have hmc : (fibUAt.{0, 4}.ext A).map (g ≫ σ).op ⟨γ, f⟩ =
      (fibUAt.{0, 4}.ext A).map g.op ((fibUAt.{0, 4}.ext A).map σ.op ⟨γ, f⟩) :=
    ConcreteCategory.congr_hom ((fibUAt.{0, 4}.ext A).map_comp σ.op g.op) ⟨γ, f⟩
  exact Sigma.ext (hmc.trans (congrArg ((fibUAt.{0, 4}.ext A).map g.op) hγf))
    ((cast_heq _ _).trans (hb.trans (cast_heq _ _).symm))

private theorem equivContr_pull {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I K J : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (e : ((fibUAtEquiv A B).app (op I) γ).down.fam.fiber (𝟙 I))
    (e' : ((fibUAtEquiv A B).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (he : HEq (((fibUAtEquiv A B).app (op I) γ).down.fam.restr σ (𝟙 I) e) e')
    (g : J ⟶ K) (b₁ : (B.app (op I) γ).down.fam.fiber (g ≫ σ))
    (b₂ : (B.app (op K) (Γ.map σ.op γ)).down.fam.fiber g) (hb : HEq b₁ b₂) :
    HEq (fibUAtSigPiContr (fibUAtEquivFibTy A B) γ e (g ≫ σ) b₁)
        (fibUAtSigPiContr (fibUAtEquivFibTy A B) (Γ.map σ.op γ) e' g b₂) :=
  @fibUAtSigPiContr_restr_heq Γ (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B))
    (fibUAt.{0, 4}.disp (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ≫ B)
    (fibUAtEquivFibTy A B) (fibUAtEquivBody A B) rfl I K J σ γ e e' he g b₁ b₂ hb

private theorem equivToFib_pull_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I K J : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (f' : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (hMap : HEq ((famMapOfSemanticFn A B γ f).pull σ) (famMapOfSemanticFn A B (Γ.map σ.op γ) f'))
    (g : J ⟶ K) (b₁ : ((B.app (op I) γ).down.pull σ).fam.fiber g)
    (b₂ : (B.app (op K) (Γ.map σ.op γ)).down.fam.fiber g) (hb : HEq b₁ b₂)
    (hpt : equivPt A B γ f (g ≫ σ) b₁ = equivPt A B (Γ.map σ.op γ) f' g b₂)
    (fe₁ : FiberElem ((A.app (op I) γ).down.pull σ).fam ((B.app (op I) γ).down.pull σ).fam
      ((famMapOfSemanticFn A B γ f).pull σ) g b₁)
    (fe₂ : FiberElem (A.app (op K) (Γ.map σ.op γ)).down.fam (B.app (op K) (Γ.map σ.op γ)).down.fam
      (famMapOfSemanticFn A B (Γ.map σ.op γ) f') g b₂)
    (hfe : HEq fe₁ fe₂) :
    HEq (equivToFib A B γ f (g ≫ σ) b₁ (CubicalEquiv.FiberElem.unpull σ fe₁))
        (equivToFib A B (Γ.map σ.op γ) f' g b₂ fe₂) := by
  have hA' : (A.app (op K) (Γ.map σ.op γ)).down = (A.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
  have hB' : (B.app (op K) (Γ.map σ.op γ)).down = (B.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ.op) γ)
  have hA := hA'.symm
  have hB := hB'.symm
  have hfe_val : HEq fe₁.val fe₂.val := by
    have haux : ∀ {X₁ X₂ Y₁ Y₂ : HSFam.{0} K} (_ : X₁ = X₂) (_ : Y₁ = Y₂)
        {m₁ : FamMap X₁ Y₁} {m₂ : FamMap X₂ Y₂} (_ : HEq m₁ m₂)
        {b₁ : Y₁.fiber g} {b₂ : Y₂.fiber g} (_ : HEq b₁ b₂)
        (u₁ : FiberElem X₁ Y₁ m₁ g b₁) (u₂ : FiberElem X₂ Y₂ m₂ g b₂),
        HEq u₁ u₂ → HEq u₁.val u₂.val := by
      rintro _ _ _ _ rfl rfl _ _ hm _ _ hb' _ _ hu
      cases eq_of_heq hm; cases eq_of_heq hb'; cases eq_of_heq hu; rfl
    exact haux (congrArg FibFam.fam hA) (congrArg FibFam.fam hB) hMap hb fe₁ fe₂ hfe
  have hfe_path : HEq fe₁.path fe₂.path := by
    have haux : ∀ {X₁ X₂ Y₁ Y₂ : HSFam.{0} K} (_ : X₁ = X₂) (_ : Y₁ = Y₂)
        {m₁ : FamMap X₁ Y₁} {m₂ : FamMap X₂ Y₂} (_ : HEq m₁ m₂)
        {b₁ : Y₁.fiber g} {b₂ : Y₂.fiber g} (_ : HEq b₁ b₂)
        (u₁ : FiberElem X₁ Y₁ m₁ g b₁) (u₂ : FiberElem X₂ Y₂ m₂ g b₂),
        HEq u₁ u₂ → HEq u₁.path u₂.path := by
      rintro _ _ _ _ rfl rfl _ _ hm _ _ hb' _ _ hu
      cases eq_of_heq hm; cases eq_of_heq hb'; cases eq_of_heq hu; rfl
    exact haux (congrArg FibFam.fam hA) (congrArg FibFam.fam hB) hMap hb fe₁ fe₂ hfe
  have hAgσ : (A.app (op J) (Γ.map (g ≫ σ).op γ)).down = (A.app (op I) γ).down.pull (g ≫ σ) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality (g ≫ σ).op) γ)
  have hAg : (A.app (op J) (Γ.map g.op (Γ.map σ.op γ))).down = (A.app (op K) (Γ.map σ.op γ)).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) (Γ.map σ.op γ))
  have ha_eq : HEq
      (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hAgσ.symm) fe₁.val)
      (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hAg.symm) fe₂.val) :=
    (cast_heq _ _).trans (hfe_val.trans (cast_heq _ _).symm)
  let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
  let dF := fibUAt.{0, 4}.disp Arr
  let dB := fibUAt.{0, 4}.disp (dF ≫ B)
  let A_fb := dB ≫ dF ≫ A
  refine @fibUAtSigMk_heq (fibUAt.{0, 4}.ext (dF ≫ B)) A_fb
    (fibUAtEquivFibIdTy A B) (fibUAtEquivFibTy A B) rfl J _ _ hpt
    (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hAgσ.symm) fe₁.val)
    (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hAg.symm) fe₂.val) ha_eq
    (equivToFibSw A B γ f (g ≫ σ) b₁ (CubicalEquiv.FiberElem.unpull σ fe₁))
    (equivToFibSw A B (Γ.map σ.op γ) f' g b₂ fe₂) ?_
  refine equivFibId_heq A B (Sigma.ext hpt ha_eq)
    (equivToFibSw A B γ f (g ≫ σ) b₁ (CubicalEquiv.FiberElem.unpull σ fe₁))
    (equivToFibSw A B (Γ.map σ.op γ) f' g b₂ fe₂) ?_
    ((equivToFibSw_cof_eq A B γ f (g ≫ σ) b₁ (CubicalEquiv.FiberElem.unpull σ fe₁)).trans
      (equivToFibSw_cof_eq A B (Γ.map σ.op γ) f' g b₂ fe₂).symm)
  exact (equivToFibSw_path_heq A B γ f (g ≫ σ) b₁ (CubicalEquiv.FiberElem.unpull σ fe₁)).trans
    ((cast_heq (congrArg (B.app (op I) γ).down.fam.fiber (Category.assoc (CubeCat.wk J) g σ)) fe₁.path).trans
      (hfe_path.trans (equivToFibSw_path_heq A B (Γ.map σ.op γ) f' g b₂ fe₂).symm))

private theorem equivOfFib_pull_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I K J : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (f' : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (hMap : HEq ((famMapOfSemanticFn A B γ f).pull σ) (famMapOfSemanticFn A B (Γ.map σ.op γ) f'))
    (g : J ⟶ K) (b₁ : ((B.app (op I) γ).down.pull σ).fam.fiber g)
    (b₂ : (B.app (op K) (Γ.map σ.op γ)).down.fam.fiber g) (hb : HEq b₁ b₂)
    (hpt : equivPt A B γ f (g ≫ σ) b₁ = equivPt A B (Γ.map σ.op γ) f' g b₂)
    (x₁ : ((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f (g ≫ σ) b₁)).down.fam.fiber (𝟙 J))
    (x₂ : ((fibUAtEquivFibTy A B).app (op J) (equivPt A B (Γ.map σ.op γ) f' g b₂)).down.fam.fiber (𝟙 J))
    (hx : HEq x₁ x₂) :
    HEq (CubicalEquiv.FiberElem.repull σ (equivOfFib A B γ f (g ≫ σ) b₁ x₁))
        (equivOfFib A B (Γ.map σ.op γ) f' g b₂ x₂) := by
  have hA' : (A.app (op K) (Γ.map σ.op γ)).down = (A.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
  have hB' : (B.app (op K) (Γ.map σ.op γ)).down = (B.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ.op) γ)
  have hA := hA'.symm
  have hB := hB'.symm
  have hfe_ext : ∀ {X₁ X₂ Y₁ Y₂ : HSFam.{0} K} (_ : X₁ = X₂) (_ : Y₁ = Y₂)
      {m₁ : FamMap X₁ Y₁} {m₂ : FamMap X₂ Y₂} (_ : HEq m₁ m₂)
      {b₁ : Y₁.fiber g} {b₂ : Y₂.fiber g} (_ : HEq b₁ b₂)
      (u₁ : FiberElem X₁ Y₁ m₁ g b₁) (u₂ : FiberElem X₂ Y₂ m₂ g b₂),
      HEq u₁.val u₂.val → HEq u₁.path u₂.path → HEq u₁ u₂ := by
    rintro _ _ _ _ rfl rfl _ _ hm _ _ hb' u₁ u₂ hv hp
    cases eq_of_heq hm; cases eq_of_heq hb'
    exact heq_of_eq (FiberElem.ext (eq_of_heq hv) (eq_of_heq hp))
  let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
  let dF := fibUAt.{0, 4}.disp Arr
  let dB := fibUAt.{0, 4}.disp (dF ≫ B)
  let A_fb := dB ≫ dF ≫ A
  have hfst : HEq x₁.1 x₂.1 := by
    have haux : ∀ (Δ : cSet.{4}) (X : Δ ⟶ fibUAt.{0, 4}.Ty)
        (P : fibUAt.{0, 4}.ext X ⟶ fibUAt.{0, 4}.Ty) (F : Δ ⟶ fibUAt.{0, 4}.Ty) (hF : F = fibUAtSig P)
        (p₁ p₂ : Δ.obj (op J)) (_ : p₁ = p₂)
        (z₁ : (F.app (op J) p₁).down.fam.fiber (𝟙 J))
        (z₂ : (F.app (op J) p₂).down.fam.fiber (𝟙 J)),
        HEq z₁ z₂ →
        HEq (cast (congrArg (fun Q : Δ ⟶ fibUAt.{0, 4}.Ty => (Q.app (op J) p₁).down.fam.fiber (𝟙 J)) hF) z₁).1
            (cast (congrArg (fun Q : Δ ⟶ fibUAt.{0, 4}.Ty => (Q.app (op J) p₂).down.fam.fiber (𝟙 J)) hF) z₂).1 := by
      rintro _ _ _ _ rfl _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    exact haux (fibUAt.{0, 4}.ext (dF ≫ B)) A_fb (fibUAtEquivFibIdTy A B) (fibUAtEquivFibTy A B) rfl _ _ hpt x₁ x₂ hx
  refine hfe_ext (congrArg FibFam.fam hA) (congrArg FibFam.fam hB) hMap hb _ _ ?_ ?_
  · exact (equivOfFib_val_heq A B γ f (g ≫ σ) b₁ x₁).trans
      (hfst.trans (equivOfFib_val_heq A B (Γ.map σ.op γ) f' g b₂ x₂).symm)
  · dsimp only [CubicalEquiv.FiberElem.repull]
    refine (cast_heq _ _).trans ((equivOfFib_path_heq A B γ f (g ≫ σ) b₁ x₁).trans ?_)
    have hsnd : HEq
        (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f (g ≫ σ) b₁) x₁)
        (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B (Γ.map σ.op γ) f' g b₂) x₂) := by
      have haux : ∀ (Δ : cSet.{4}) (X : Δ ⟶ fibUAt.{0, 4}.Ty)
          (P : fibUAt.{0, 4}.ext X ⟶ fibUAt.{0, 4}.Ty) (F : Δ ⟶ fibUAt.{0, 4}.Ty) (hF : F = fibUAtSig P)
          (p₁ p₂ : Δ.obj (op J)) (_ : p₁ = p₂)
          (z₁ : (F.app (op J) p₁).down.fam.fiber (𝟙 J))
          (z₂ : (F.app (op J) p₂).down.fam.fiber (𝟙 J)),
          HEq z₁ z₂ →
          HEq (fibUAtSigSndAt P p₁ (cast (congrArg (fun Q : Δ ⟶ fibUAt.{0, 4}.Ty => (Q.app (op J) p₁).down.fam.fiber (𝟙 J)) hF) z₁))
              (fibUAtSigSndAt P p₂ (cast (congrArg (fun Q : Δ ⟶ fibUAt.{0, 4}.Ty => (Q.app (op J) p₂).down.fam.fiber (𝟙 J)) hF) z₂)) := by
        rintro _ _ _ _ rfl _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      exact haux (fibUAt.{0, 4}.ext (dF ≫ B)) A_fb (fibUAtEquivFibIdTy A B) (fibUAtEquivFibTy A B) rfl _ _ hpt x₁ x₂ hx
    exact (equivFibId_swanToPath_heq A B (Sigma.ext hpt hfst) _ _ hsnd).trans
      (equivOfFib_path_heq A B (Γ.map σ.op γ) f' g b₂ x₂).symm

/-- Naturality of `cubicalEquivOfSemanticEquiv` under restriction along `σ : K ⟶ I`. -/
theorem cubicalEquivOfSemanticEquiv_pull {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I K : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (e : ((fibUAtEquiv A B).app (op I) γ).down.fam.fiber (𝟙 I))
    (e' : ((fibUAtEquiv A B).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (he : HEq (((fibUAtEquiv A B).app (op I) γ).down.fam.restr σ (𝟙 I) e) e') :
    HEq ((cubicalEquivOfSemanticEquiv A B γ e).pull σ)
        (cubicalEquivOfSemanticEquiv A B (Γ.map σ.op γ) e') := by
  have hA' : (A.app (op K) (Γ.map σ.op γ)).down = (A.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
  have hB' : (B.app (op K) (Γ.map σ.op γ)).down = (B.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ.op) γ)
  have hA := hA'.symm
  have hB := hB'.symm
  have hcongr : ∀ {A₁ A₂ B₁ B₂ : FibFam.{0} K} (_ : A₁ = A₂) (_ : B₁ = B₂)
      (D₁ : ContrFiberData A₁ B₁) (D₂ : ContrFiberData A₂ B₂),
      HEq D₁ D₂ → HEq (cubicalEquivOfContrFibers D₁) (cubicalEquivOfContrFibers D₂) := by
    rintro _ _ _ _ rfl rfl _ _ hD; cases eq_of_heq hD; rfl
  rw [cubicalEquivOfSemanticEquiv, cubicalEquivOfSemanticEquiv, cubicalEquivOfContrFibers_pull]
  refine hcongr hA hB
    ((contrFiberDataOfSemanticEquiv A B γ e).pull σ)
    (contrFiberDataOfSemanticEquiv A B (Γ.map σ.op γ) e') ?_
  have he1 : HEq (((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.restr σ (𝟙 I) e.1) e'.1 :=
    (fibUAtSig_fst_heq (fibUAtEquivBody A B) σ γ e e' he.symm).symm
  have hMap : HEq ((famMapOfSemanticFn A B γ e.1).pull σ) (famMapOfSemanticFn A B (Γ.map σ.op γ) e'.1) :=
    famMapOfSemanticFn_pull A B σ γ e.1 e'.1 he1
  have hpt : ∀ {J : CubeCat} (g : J ⟶ K) (b₁ : ((B.app (op I) γ).down.pull σ).fam.fiber g)
      (b₂ : (B.app (op K) (Γ.map σ.op γ)).down.fam.fiber g),
      HEq b₁ b₂ → equivPt A B γ e.1 (g ≫ σ) b₁ = equivPt A B (Γ.map σ.op γ) e'.1 g b₂ :=
    fun {J} g b₁ b₂ hb =>
      @fibUAtExtPt_pull Γ (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B))
        (fibUAt.{0, 4}.disp (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ≫ B)
        I K J σ γ e.1 e'.1 he1 g b₁ b₂ hb
  refine contrFiberData_heq hA hB
    ((contrFiberDataOfSemanticEquiv A B γ e).pull σ)
    (contrFiberDataOfSemanticEquiv A B (Γ.map σ.op γ) e') hMap
    (fun g b₁ b₂ hb => congrArg (fun p => ((fibUAtEquivFibTy A B).app (op _) p).down) (hpt g b₁ b₂ hb))
    (fun g b₁ b₂ hb fe₁ fe₂ hfe => equivToFib_pull_heq A B σ γ e.1 e'.1 hMap g b₁ b₂ hb (hpt g b₁ b₂ hb) fe₁ fe₂ hfe)
    (fun g b₁ b₂ hb x₁ x₂ hx => equivOfFib_pull_heq A B σ γ e.1 e'.1 hMap g b₁ b₂ hb (hpt g b₁ b₂ hb) x₁ x₂ hx)
    (fun g b₁ b₂ hb => equivContr_pull A B σ γ e e' he g b₁ b₂ hb)

/-! ## 2. `polySigma 0 0` and `el` Helpers on `cubicalUHomSeq` -/

private theorem cubicalHomOfLe00_eq_id' :
    cubicalUHomSeq.homOfLe 0 0 = Hom.id cubicalUHomSeq[0] := by
  simp [UHomSeq.homOfLe]

private theorem cubicalHomOfLe00_extIso_hom' {Γ : cSet.{4}} (A : Γ ⟶ cubicalUHomSeq[0].Ty) :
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

theorem cubicalPolySig00_Sig {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[0].Ty) :
    (cubicalUHomSeq.polySig 0 0).Sig B = fibUAtSig B := by
  have h0 : (cubicalUHomSeq.polySig 0 0).Sig B =
      (polySigmaOfMonomorphic (fibUAt_polySigma.{0, 4}) (Hom.id cubicalUHomSeq[0]) (Hom.id cubicalUHomSeq[0])).Sig B := by
    change (polySigmaOfMonomorphic (fibUAt_polySigma.{0, 4})
      (cubicalUHomSeq.homOfLe 0 0) (cubicalUHomSeq.homOfLe 0 0)).Sig B = _
    rw [cubicalHomOfLe00_eq_id']
  rw [h0]
  have haux : ∀ (A₁ A₂ : Γ ⟶ fibUAt.{0, 4}.Ty) (_ : A₁ = A₂)
      (B₁ : fibUAt.{0, 4}.ext A₁ ⟶ fibUAt.{0, 4}.Ty) (B₂ : fibUAt.{0, 4}.ext A₂ ⟶ fibUAt.{0, 4}.Ty),
      HEq B₁ B₂ → fibUAtSig B₁ = fibUAtSig B₂ := by
    rintro _ _ rfl _ _ hB; cases eq_of_heq hB; rfl
  refine haux _ _ (Category.comp_id A) _ B ?_
  have hcomp : ∀ (A₁ : Γ ⟶ cubicalUHomSeq[0].Ty) (_ : A₁ = A)
      (f : cubicalUHomSeq[0].ext A₁ ⟶ cubicalUHomSeq[0].ext A),
      HEq f (𝟙 (cubicalUHomSeq[0].ext A)) →
      HEq (f ≫ B ≫ (Hom.id cubicalUHomSeq[0]).mapTy) B := by
    rintro _ rfl f hf
    cases eq_of_heq hf
    exact heq_of_eq (by simp [Hom.id])
  exact hcomp _ (Category.comp_id A) _ (cubicalHomOfLe00_extIso_hom' A)

/-- Pointwise evaluation of `cubicalUHomSeq.el` at level 0: `(el v).app I γ` is literally the
    casted fiber element `(v.app I γ).down.2 : FibFam.{0} I`. -/
theorem cubicalUHomSeq_el_zero_app {Γ : cSet.{4}} (v : Γ ⟶ cubicalUHomSeq[1].Tm)
    (hv : v ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    {I : CubeCat} (γ : Γ.obj (op I)) :
    ((cubicalUHomSeq.el (by get_elem_tactic) v hv).app (op I) γ).down =
      cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hv (op I)) γ)))
        (v.app (op I) γ).down.2 := by
  have hlift := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cubicalUHomSeq.code_el (by get_elem_tactic) v hv) (op I)) γ
  have hsnd : ∀ {p q : Σ X : FibFam.{1} I, X.fam.fiber (𝟙 I)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  exact eq_of_heq ((hsnd (congrArg ULift.down hlift)).trans (cast_heq _ _).symm)

/-- Extract the fiber component of `γ : (fibUAt.ext F).obj (op I)` at `𝟙 I` without unfolding `F`. -/
def fibUAtExtSnd {Γ : cSet.{4}} (F : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : (fibUAt.{0, 4}.ext F).obj (op I)) :
    (F.app (op I) γ.1).down.fam.fiber (𝟙 I) :=
  γ.2

/-- Extract the fiber component of `(fibUAt.ext F).map σ.op γ` at `Γ.map σ.op γ.1` without unfolding `F`. -/
abbrev fibUAtExtMapSnd {Γ : cSet.{4}} (F : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (σ : J ⟶ I) (γ : (fibUAt.{0, 4}.ext F).obj (op I)) :
    (F.app (op J) (Γ.map σ.op γ.1)).down.fam.fiber (𝟙 J) :=
  fibUAtExtSnd F ((fibUAt.{0, 4}.ext F).map σ.op γ)

theorem fibUAtExtMapSnd_heq {Γ : cSet.{4}} (F : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (σ : J ⟶ I) (γ : (fibUAt.{0, 4}.ext F).obj (op I)) :
    HEq ((F.app (op I) γ.1).down.fam.restr σ (𝟙 I) (fibUAtExtSnd F γ))
      (fibUAtExtMapSnd F σ γ) :=
  (cast_heq _ _).symm

section StrictUaWitness

attribute [local irreducible] fibUAtEquiv

/-- Abstract `strictUaSwan` natural transformation parameterized by an arbitrary semantic family `F`
    and equivalence extractor `toEquiv`, keeping `F` and `toEquiv` opaque during `NatTrans` checking. -/
def fibUAtStrictUaOfMap {Γ : cSet.{4}} (A B F : Γ ⟶ fibUAt.{0, 4}.Ty)
    (toEquiv : ∀ {I : CubeCat} (γ : Γ.obj (op I)),
      (F.app (op I) γ).down.fam.fiber (𝟙 I) →
      CubicalEquiv (A.app (op I) γ).down (B.app (op I) γ).down)
    (toEquiv_pull : ∀ {I J : CubeCat} (σ : J ⟶ I) (γ : Γ.obj (op I))
      (e₁ : (F.app (op I) γ).down.fam.fiber (𝟙 I))
      (e₂ : (F.app (op J) (Γ.map σ.op γ)).down.fam.fiber (𝟙 J)),
      HEq ((F.app (op I) γ).down.fam.restr σ (𝟙 I) e₁) e₂ →
      HEq ((toEquiv γ e₁).pull σ) (toEquiv (Γ.map σ.op γ) e₂)) :
    fibUAt.{0, 4}.ext F ⟶ fibUAt.{1, 4}.Tm where
  app := fun ⟨I⟩ => TypeCat.ofHom fun γ =>
    ULift.up ⟨fibSwanIdFam (univFibFam.{0} I) (A.app (op I) γ.1).down (B.app (op I) γ.1).down,
      strictUaSwan (toEquiv γ.1 (fibUAtExtSnd F γ))⟩
  naturality X Y f := by
    cases X with | op I =>
    cases Y with | op J =>
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    let σ : J ⟶ I := f.unop
    have hA_pull' : (A.app (op J) (Γ.map σ.op γ.1)).down = (A.app (op I) γ.1).down.pull σ :=
      congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ.1)
    have hB_pull' : (B.app (op J) (Γ.map σ.op γ.1)).down = (B.app (op I) γ.1).down.pull σ :=
      congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ.op) γ.1)
    have hK : fibSwanIdFam (univFibFam.{0} J)
          (A.app (op J) (Γ.map σ.op γ.1)).down (B.app (op J) (Γ.map σ.op γ.1)).down =
        (fibSwanIdFam (univFibFam.{0} I) (A.app (op I) γ.1).down (B.app (op I) γ.1).down).pull σ := by
      rw [hA_pull', hB_pull']
      exact (fibSwanIdFam_pull σ (univFibFam.{0} I) (A.app (op I) γ.1).down (B.app (op I) γ.1).down).symm
    refine Sigma.ext hK ?_
    have he_pull : HEq ((toEquiv γ.1 (fibUAtExtSnd F γ)).pull σ)
        (toEquiv (Γ.map σ.op γ.1) (fibUAtExtMapSnd F σ γ)) :=
      toEquiv_pull σ γ.1 (fibUAtExtSnd F γ) (fibUAtExtMapSnd F σ γ) (fibUAtExtMapSnd_heq F σ γ)
    have h1 : ∀ {A₁ A₂' B₁ B₂' : FibFam.{0} J} (_ : A₁ = A₂') (_ : B₁ = B₂')
        (e₁' : CubicalEquiv A₁ B₁) (e₂' : CubicalEquiv A₂' B₂'),
        HEq e₁' e₂' → HEq (strictUaSwan e₁') (strictUaSwan e₂') := by
      rintro _ _ _ _ rfl rfl _ _ he'; cases eq_of_heq he'; rfl
    exact (h1 hA_pull'.symm hB_pull'.symm _ _ he_pull).symm.trans (strictUaSwan_pull σ _).symm

theorem fibUAtStrictUaOfMap_tp_app {Γ : cSet.{4}} (A B F : Γ ⟶ fibUAt.{0, 4}.Ty)
    (toEquiv : ∀ {I : CubeCat} (γ : Γ.obj (op I)),
      (F.app (op I) γ).down.fam.fiber (𝟙 I) →
      CubicalEquiv (A.app (op I) γ).down (B.app (op I) γ).down)
    (toEquiv_pull : ∀ {I J : CubeCat} (σ : J ⟶ I) (γ : Γ.obj (op I))
      (e₁ : (F.app (op I) γ).down.fam.fiber (𝟙 I))
      (e₂ : (F.app (op J) (Γ.map σ.op γ)).down.fam.fiber (𝟙 J)),
      HEq ((F.app (op I) γ).down.fam.restr σ (𝟙 I) e₁) e₂ →
      HEq ((toEquiv γ e₁).pull σ) (toEquiv (Γ.map σ.op γ) e₂))
    {I : CubeCat} (γ : (fibUAt.{0, 4}.ext F).obj (op I)) :
    (fibUAtStrictUaOfMap A B F toEquiv toEquiv_pull ≫ fibUAt.{1, 4}.tp).app (op I) γ =
      ULift.up (fibSwanIdFam (univFibFam.{0} I) (A.app (op I) γ.1).down (B.app (op I) γ.1).down) := rfl

/-- Generic univalence term `fibUAtStrictUa A B : ext (fibUAtEquiv A B) ⟶ fibUAt.{1, 4}.Tm`
    for arbitrary abstract `Γ`, `A`, `B`, sending `(γ, e)` to `strictUaSwan e`. -/
def fibUAtStrictUa {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty) :
    fibUAt.{0, 4}.ext (fibUAtEquiv A B) ⟶ fibUAt.{1, 4}.Tm :=
  fibUAtStrictUaOfMap A B (fibUAtEquiv A B)
    (fun γ e => cubicalEquivOfSemanticEquiv A B γ e)
    (fun σ γ e₁ e₂ he => cubicalEquivOfSemanticEquiv_pull A B σ γ e₁ e₂ he)

theorem fibUAtStrictUa_tp_app {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : (fibUAt.{0, 4}.ext (fibUAtEquiv A B)).obj (op I)) :
    (fibUAtStrictUa A B ≫ fibUAt.{1, 4}.tp).app (op I) γ =
      ULift.up (fibSwanIdFam (univFibFam.{0} I) (A.app (op I) γ.1).down (B.app (op I) γ.1).down) :=
  fibUAtStrictUaOfMap_tp_app A B (fibUAtEquiv A B)
    (fun γ e => cubicalEquivOfSemanticEquiv A B γ e)
    (fun σ γ e₁ e₂ he => cubicalEquivOfSemanticEquiv_pull A B σ γ e₁ e₂ he) γ

/-! ## 3. Closed Semantic Witness `cubicalUaWitness` for Untruncated Univalence -/

namespace CubicalUaCtx

abbrev Γ₀ : cubicalUHomSeq.CObj := cubicalUHomSeq.nilCObj
abbrev A₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0).wkU Γ₀.1

abbrev Γ₁ : cubicalUHomSeq.CObj := Γ₀.snoc (by get_elem_tactic) A₀
abbrev vA₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var A₀
lemma vA₁_tp : vA₁ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ₁.1 :=
  (cubicalUHomSeq[1].var_tp A₀).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _)
abbrev A₁ : Γ₁.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq.el (by get_elem_tactic) vA₁ vA₁_tp
abbrev Bty₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0).wkU Γ₁.1

abbrev Γ₂ : cubicalUHomSeq.CObj := Γ₁.snoc (by get_elem_tactic) Bty₁
abbrev d₂ : Γ₂.1 ⟶ Γ₁.1 := cubicalUHomSeq[1].disp Bty₁
abbrev vA₂ : Γ₂.1 ⟶ cubicalUHomSeq[1].Tm := d₂ ≫ vA₁
abbrev vB₂ : Γ₂.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var Bty₁
lemma vA₂_tp : vA₂ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ₂.1 := by
  rw [Category.assoc, vA₁_tp, UHom.comp_wkU]
lemma vB₂_tp : vB₂ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ₂.1 :=
  (cubicalUHomSeq[1].var_tp Bty₁).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _)
def A₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := d₂ ≫ A₁
def B₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq.el (by get_elem_tactic) vB₂ vB₂_tp

abbrev Eq₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := fibUAtEquiv A₂ B₂

abbrev Γ₃ : cubicalUHomSeq.CObj := Γ₂.snoc (by get_elem_tactic) Eq₂
abbrev d₃ : Γ₃.1 ⟶ Γ₂.1 := cubicalUHomSeq[0].disp Eq₂
abbrev vA₃ : Γ₃.1 ⟶ cubicalUHomSeq[1].Tm := d₃ ≫ vA₂
abbrev vB₃ : Γ₃.1 ⟶ cubicalUHomSeq[1].Tm := d₃ ≫ vB₂
lemma vA₃_tp : vA₃ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ₃.1 := by
  rw [Category.assoc, vA₂_tp, UHom.comp_wkU]
lemma vB₃_tp : vB₃ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ₃.1 := by
  rw [Category.assoc, vB₂_tp, UHom.comp_wkU]

abbrev K₃ : Γ₃.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.idIntro 1).Id vA₃ vB₃ vA₃_tp vB₃_tp

private lemma vA₃_eq_A₂ {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app vA₃_tp (op I)) γ)))
      (vA₃.app (op I) γ).down.2 = (A₂.app (op I) γ.1).down := by
  have h1 := cubicalUHomSeq_el_zero_app vA₃ vA₃_tp γ
  have h2 : cubicalUHomSeq.el (by get_elem_tactic) vA₃ vA₃_tp = d₃ ≫ A₂ := by
    have ha2 : A₂ = cubicalUHomSeq.el (by get_elem_tactic) vA₂ vA₂_tp :=
      cubicalUHomSeq.comp_el (by get_elem_tactic) d₂ vA₁ vA₁_tp
    rw [ha2]
    exact (cubicalUHomSeq.comp_el (by get_elem_tactic) d₃ vA₂ vA₂_tp).symm
  rw [← h1, h2]; rfl

private lemma vB₃_eq_B₂ {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app vB₃_tp (op I)) γ)))
      (vB₃.app (op I) γ).down.2 = (B₂.app (op I) γ.1).down := by
  have h1 := cubicalUHomSeq_el_zero_app vB₃ vB₃_tp γ
  have h2 : cubicalUHomSeq.el (by get_elem_tactic) vB₃ vB₃_tp = d₃ ≫ B₂ :=
    (cubicalUHomSeq.comp_el (by get_elem_tactic) d₃ vB₂ vB₂_tp).symm
  rw [← h1, h2]; rfl

theorem K₃_app_eq {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    (K₃.app (op I) γ).down =
      fibSwanIdFam (univFibFam.{0} I) (A₂.app (op I) γ.1).down (B₂.app (op I) γ.1).down := by
  change fibSwanIdFam (univFibFam.{0} I) _ _ = _
  congr 1
  · exact (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)).trans (vA₃_eq_A₂ γ)
  · exact (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)).trans (vB₃_eq_B₂ γ)

/-- Cast a morphism out of `fibUAt.{0, 4}.ext F` to `(Γ.snoc _ F).1` without unfolding `F`. -/
def fibUAtToCubical0ExtHom {Γ : cubicalUHomSeq.CObj} (F : Γ.1 ⟶ fibUAt.{0, 4}.Ty)
    (t : fibUAt.{0, 4}.ext F ⟶ fibUAt.{1, 4}.Tm) :
    (Γ.snoc (by get_elem_tactic : 0 < cubicalUHomSeq.length + 1) F).1 ⟶ cubicalUHomSeq[1].Tm := t

theorem fibUAtToCubical0ExtHom_tp_app {Γ : cubicalUHomSeq.CObj} (F : Γ.1 ⟶ fibUAt.{0, 4}.Ty)
    (t : fibUAt.{0, 4}.ext F ⟶ fibUAt.{1, 4}.Tm)
    {I : CubeCat} (γ : (Γ.snoc (by get_elem_tactic : 0 < cubicalUHomSeq.length + 1) F).1.obj (op I)) :
    (fibUAtToCubical0ExtHom F t ≫ cubicalUHomSeq[1].tp).app (op I) γ =
      (t ≫ fibUAt.{1, 4}.tp).app (op I) γ := rfl

/-- The univalence term `ua₃ : Γ₃ ⟶ cubicalUHomSeq[1].Tm` sending `(A, B, e)` to `strictUaSwan e`! -/
def ua₃ : Γ₃.1 ⟶ cubicalUHomSeq[1].Tm :=
  @fibUAtToCubical0ExtHom Γ₂ (fibUAtEquiv A₂ B₂) (fibUAtStrictUa A₂ B₂)

theorem ua₃_tp : ua₃ ≫ cubicalUHomSeq[1].tp = K₃ := by
  ext ⟨I⟩ γ
  exact (@fibUAtToCubical0ExtHom_tp_app Γ₂ (fibUAtEquiv A₂ B₂) (fibUAtStrictUa A₂ B₂) I γ).trans
    ((fibUAtStrictUa_tp_app A₂ B₂ γ).trans (congrArg ULift.up (K₃_app_eq γ).symm))

def T₂ : Γ₂.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 0 1).Pi K₃
def T₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi T₂
def T₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi T₁

def w₂ : Γ₂.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 0 1).lam K₃ ua₃ ua₃_tp
theorem w₂_tp : w₂ ≫ cubicalUHomSeq[1].tp = T₂ :=
  (cubicalUHomSeq.polyPi 0 1).lam_tp K₃ ua₃ ua₃_tp

def w₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 1 1).lam T₂ w₂ w₂_tp
theorem w₁_tp : w₁ ≫ cubicalUHomSeq[1].tp = T₁ :=
  (cubicalUHomSeq.polyPi 1 1).lam_tp T₂ w₂ w₂_tp

def w₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 1 1).lam T₁ w₁ w₁_tp
theorem w₀_tp : w₀ ≫ cubicalUHomSeq[1].tp = T₀ :=
  (cubicalUHomSeq.polyPi 1 1).lam_tp T₁ w₁ w₁_tp

end CubicalUaCtx

/-- Closed semantic witness in `Cubical.cubicalUHomSeq` for untruncated univalence `ua₀`. -/
def cubicalUaWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  CubicalUaCtx.w₀

theorem cubicalUaWitness_tp : cubicalUaWitness ≫ cubicalUHomSeq[1].tp = CubicalUaCtx.T₀ :=
  CubicalUaCtx.w₀_tp

end StrictUaWitness

/-! ## 4. Syntactic `Interpretation.ofType` Bridge for `cubicalUaExpr` -/

section SynthBridge

attribute [local irreducible] fibUAtSig fibUAtPi fibUAtId

/-- Syntactic type expression for `isContr₀ X := Σ (c : X), ∀ (x : X), Id X c x`
    given `X` at level 0. -/
def cubicalIsContrExpr {χ : Type*} (X : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .sigma 0 0 X (.pi 0 0 (X.subst .wk) (.Id ((X.subst .wk).subst .wk) (.bvar 1) (.bvar 0)))

/-- Syntactic type expression for `fiber₀ A B f b` in context `(A, B, f, b)`
    where `A = .el (.bvar 3)`, `B = .el (.bvar 2)`, `f = .bvar 1`, `b = .bvar 0`. -/
def cubicalFiberExpr (χ : Type*) : SynthLean.Expr χ :=
  .sigma 0 0 (.el (.bvar 3))
    (.Id (.el (.bvar 3))
      (.app 0 (.el (.bvar 4)) (.bvar 2) (.bvar 0))
      (.bvar 1))

/-- Syntactic type expression for `Equiv₀ A B` in context `(A : Type 0, B : Type 0)`. -/
def cubicalEquivExpr (χ : Type*) : SynthLean.Expr χ :=
  .sigma 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1)))
    (.pi 0 0 (.el (.bvar 1)) (cubicalIsContrExpr (cubicalFiberExpr χ)))

/-- Syntactic type expression for untruncated univalence at level 0:
    `∀ (A B : Type 0), Equiv₀ A B → Identity (Type 0) A B`. -/
def cubicalUaExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.univ 0)
      (.pi 0 1 (cubicalEquivExpr χ)
        (.Id (.univ 0) (.bvar 2) (.bvar 1))))

private lemma ua_mem_ofTerm_bvar_zero {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l : Nat} (llen : l < cubicalUHomSeq.length + 1) (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) :
    cubicalUHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change cubicalUHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp [UHomSeq.ExtSeq.var]

private lemma ua_mem_ofTerm_bvar_succ {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l l' n : Nat} {llen : l < cubicalUHomSeq.length + 1}
    (llen' : l' < cubicalUHomSeq.length + 1) (A : Γ.1 ⟶ cubicalUHomSeq[l'].Ty)
    {v : Γ.1 ⟶ cubicalUHomSeq[l].Tm} (hv : v ∈ I.ofTerm Γ l (.bvar n) llen) :
    cubicalUHomSeq[l'].disp A ≫ v ∈ I.ofTerm (Γ.snoc llen' A) l (.bvar (n + 1)) llen := by
  change cubicalUHomSeq[l'].disp A ≫ v ∈ (Γ.2.snoc llen' A).var llen (n + 1)
  change v ∈ Γ.2.var llen n at hv
  simp only [UHomSeq.ExtSeq.var, Part.bind_eq_bind, Part.pure_eq_some, Part.mem_bind_iff,
    Part.mem_some_iff]
  exact ⟨v, hv, rfl⟩

private lemma ua_app_disp_var_eq_unLam
    {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty} (B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[0].Ty)
    (f : Γ ⟶ cubicalUHomSeq[0].Tm) (hf : f ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B) :
    (cubicalUHomSeq.polyPi 0 0).app
      (cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A) A (cubicalUHomSeq[0].disp A ≫ A) rfl ≫ B)
      (cubicalUHomSeq[0].disp A ≫ f)
      ((Category.assoc _ _ _).trans
        ((congrArg (cubicalUHomSeq[0].disp A ≫ ·) hf).trans
          ((cubicalUHomSeq.polyPi 0 0).Pi_comp (cubicalUHomSeq[0].disp A) A rfl B).symm))
      (cubicalUHomSeq[0].var A) (cubicalUHomSeq[0].var_tp A) =
    (cubicalUHomSeq.polyPi 0 0).unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [(cubicalUHomSeq.polyPi 0 0).unLam_comp (cubicalUHomSeq[0].disp A) rfl f hf, ← Category.assoc]
  have hsec : cubicalUHomSeq[0].sec (cubicalUHomSeq[0].disp A ≫ A) (cubicalUHomSeq[0].var A) (cubicalUHomSeq[0].var_tp A) ≫
      cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A) A (cubicalUHomSeq[0].disp A ≫ A) rfl =
      𝟙 (cubicalUHomSeq[0].ext A) := by
    apply (cubicalUHomSeq[0].disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
  rw [hsec, Category.id_comp]

private lemma cubicalIdIntro0_Id {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (a b : Γ ⟶ cubicalUHomSeq[0].Tm)
    (ha : a ≫ cubicalUHomSeq[0].tp = A) (hb : b ≫ cubicalUHomSeq[0].tp = A) :
    (cubicalUHomSeq.idIntro 0).Id a b ha hb = fibUAtId a b ha hb := rfl

private lemma ua_fibUAtIsContr_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {X : Γ.1 ⟶ cubicalUHomSeq[0].Ty} {eX : SynthLean.Expr χ}
    (hX : X ∈ I.ofType Γ 0 eX) :
    fibUAtIsContr X ∈ I.ofType Γ 0 (cubicalIsContrExpr eX) := by
  let Γ_c := Γ.snoc (by get_elem_tactic) X
  let d_c : Γ_c.1 ⟶ Γ.1 := cubicalUHomSeq[0].disp X
  let X_c : Γ_c.1 ⟶ cubicalUHomSeq[0].Ty := d_c ≫ X
  let Γ_cx := Γ_c.snoc (by get_elem_tactic) X_c
  let d_cx : Γ_cx.1 ⟶ Γ_c.1 := cubicalUHomSeq[0].disp X_c
  let X_cx : Γ_cx.1 ⟶ cubicalUHomSeq[0].Ty := d_cx ≫ X_c
  let c_c : Γ_c.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var X
  let c_cx : Γ_cx.1 ⟶ cubicalUHomSeq[0].Tm := d_cx ≫ c_c
  let x_cx : Γ_cx.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var X_c
  have hXc : X_c ∈ I.ofType Γ_c 0 (eX.subst .wk) := I.mem_ofType_wk (by get_elem_tactic) hX
  have hXcx : X_cx ∈ I.ofType Γ_cx 0 ((eX.subst .wk).subst .wk) := I.mem_ofType_wk (by get_elem_tactic) hXc
  have hc_c : c_c ∈ I.ofTerm Γ_c 0 (.bvar 0) :=
    ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) X
  have hc_cx : c_cx ∈ I.ofTerm Γ_cx 0 (.bvar 1) :=
    ua_mem_ofTerm_bvar_succ I (l' := 0) (by get_elem_tactic) X_c hc_c
  have hx_cx : x_cx ∈ I.ofTerm Γ_cx 0 (.bvar 0) :=
    ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) X_c
  have hc_tp : c_cx ≫ cubicalUHomSeq[0].tp = X_cx :=
    (Category.assoc d_cx c_c _).trans (congrArg (d_cx ≫ ·) (cubicalUHomSeq[0].var_tp X))
  have hx_tp : x_cx ≫ cubicalUHomSeq[0].tp = X_cx := cubicalUHomSeq[0].var_tp X_c
  have hId : fibUAtId c_cx x_cx hc_tp hx_tp ∈ I.ofType Γ_cx 0 (.Id ((eX.subst .wk).subst .wk) (.bvar 1) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨X_cx, hXcx, c_cx, hc_cx, x_cx, hx_cx, hc_tp, hx_tp,
      (cubicalIdIntro0_Id c_cx x_cx hc_tp hx_tp).symm⟩
  have hPi : fibUAtPi (fibUAtId c_cx x_cx hc_tp hx_tp) ∈
      I.ofType Γ_c 0 (.pi 0 0 (eX.subst .wk) (.Id ((eX.subst .wk).subst .wk) (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_pi.2 ⟨rfl, X_c, hXc, fibUAtId c_cx x_cx hc_tp hx_tp, hId, (cubicalPolyPi00_Pi _).symm⟩
  exact I.mem_ofType_sigma.2 ⟨rfl, X, hX, fibUAtPi (fibUAtId c_cx x_cx hc_tp hx_tp), hPi, (cubicalPolySig00_Sig _).symm⟩

private lemma ua_fibUAtFiber_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj}
    {A B : Γ.1 ⟶ cubicalUHomSeq[0].Ty}
    {f b : Γ.1 ⟶ cubicalUHomSeq[0].Tm}
    (hf_tp : f ≫ cubicalUHomSeq[0].tp = fibUAtPi (cubicalUHomSeq[0].disp A ≫ B))
    (hb_tp : b ≫ cubicalUHomSeq[0].tp = B)
    (hA : A ∈ I.ofType Γ 0 (.el (.bvar 3)))
    (hB : B ∈ I.ofType Γ 0 (.el (.bvar 2)))
    (hf : f ∈ I.ofTerm Γ 0 (.bvar 1))
    (hb : b ∈ I.ofTerm Γ 0 (.bvar 0)) :
    fibUAtSig (fibUAtId
      (fibUAtUnLam (cubicalUHomSeq[0].disp A ≫ B) f hf_tp)
      (cubicalUHomSeq[0].disp A ≫ b)
      (fibUAtUnLam_tp (cubicalUHomSeq[0].disp A ≫ B) f hf_tp)
      ((Category.assoc (cubicalUHomSeq[0].disp A) b _).trans (congrArg (cubicalUHomSeq[0].disp A ≫ ·) hb_tp))) ∈
      I.ofType Γ 0 (cubicalFiberExpr χ) := by
  let Γ_a := Γ.snoc (by get_elem_tactic) A
  let dA : Γ_a.1 ⟶ Γ.1 := cubicalUHomSeq[0].disp A
  let B_a : Γ_a.1 ⟶ cubicalUHomSeq[0].Ty := dA ≫ B
  let A_a : Γ_a.1 ⟶ cubicalUHomSeq[0].Ty := dA ≫ A
  let a_a : Γ_a.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var A
  have hB_a : B_a ∈ I.ofType Γ_a 0 (.el (.bvar 3)) := I.mem_ofType_wk (by get_elem_tactic) hB
  have hB_aa : cubicalUHomSeq[0].disp A_a ≫ B_a ∈ I.ofType (Γ_a.snoc (by get_elem_tactic) A_a) 0 (.el (.bvar 4)) :=
    I.mem_ofType_wk (by get_elem_tactic) hB_a
  have hf_a : dA ≫ f ∈ I.ofTerm Γ_a 0 (.bvar 2) := ua_mem_ofTerm_bvar_succ I (l' := 0) (by get_elem_tactic) A hf
  have hb_a : dA ≫ b ∈ I.ofTerm Γ_a 0 (.bvar 1) := ua_mem_ofTerm_bvar_succ I (l' := 0) (by get_elem_tactic) A hb
  have ha_a : a_a ∈ I.ofTerm Γ_a 0 (.bvar 0) := ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) A
  have hf_tp' : f ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polyPi 0 0).Pi B_a :=
    hf_tp.trans (cubicalPolyPi00_Pi B_a).symm
  have hsw_B : cubicalUHomSeq[0].substWk dA A A_a rfl ≫ B_a = cubicalUHomSeq[0].disp A_a ≫ B_a :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B) (cubicalUHomSeq[0].substWk_disp dA A A_a rfl)).trans (Category.assoc _ _ _))
  have hB_aa' : cubicalUHomSeq[0].substWk dA A A_a rfl ≫ B_a ∈
      I.ofType (Γ_a.snoc (by get_elem_tactic) A_a) 0 (.el (.bvar 4)) := by
    rwa [hsw_B]
  let fa : Γ_a.1 ⟶ cubicalUHomSeq[0].Tm := fibUAtUnLam B_a f hf_tp
  have hfa_eq : (cubicalUHomSeq.polyPi 0 0).unLam B_a f hf_tp' = fa := cubicalPolyPi00_unLam B_a f hf_tp'
  have hfa : fa ∈ I.ofTerm Γ_a 0 (.app 0 (.el (.bvar 4)) (.bvar 2) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, dA ≫ f, hf_a,
      a_a, ha_a, A_a, cubicalUHomSeq[0].var_tp A,
      cubicalUHomSeq[0].substWk dA A A_a rfl ≫ B_a, hB_aa',
      (Category.assoc _ _ _).trans
        ((congrArg (dA ≫ ·) hf_tp').trans
          ((cubicalUHomSeq.polyPi 0 0).Pi_comp dA A rfl B_a).symm),
      hfa_eq.symm.trans (ua_app_disp_var_eq_unLam B_a f hf_tp').symm⟩
  have hfa_tp : fa ≫ cubicalUHomSeq[0].tp = B_a := fibUAtUnLam_tp B_a f hf_tp
  have hba_tp : (dA ≫ b) ≫ cubicalUHomSeq[0].tp = B_a :=
    (Category.assoc dA b _).trans (congrArg (dA ≫ ·) hb_tp)
  have hId : fibUAtId fa (dA ≫ b) hfa_tp hba_tp ∈ I.ofType Γ_a 0
      (.Id (.el (.bvar 3)) (.app 0 (.el (.bvar 4)) (.bvar 2) (.bvar 0)) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨B_a, hB_a, fa, hfa, dA ≫ b, hb_a,
      hfa_tp, hba_tp, (cubicalIdIntro0_Id fa (dA ≫ b) hfa_tp hba_tp).symm⟩
  exact I.mem_ofType_sigma.2 ⟨rfl, A, hA, fibUAtId fa (dA ≫ b) hfa_tp hba_tp, hId, (cubicalPolySig00_Sig _).symm⟩

private lemma ua_Eq₂_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq) :
    CubicalUaCtx.Eq₂ ∈ I.ofType CubicalUaCtx.Γ₂ 0 (cubicalEquivExpr χ) := by
  open CubicalUaCtx in
  have hvA₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hvA₂ : vA₂ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := ua_mem_ofTerm_bvar_succ I (l' := 1) (by get_elem_tactic) Bty₁ hvA₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₂, hvA₂, vA₂_tp, cubicalUHomSeq.comp_el (by get_elem_tactic) d₂ vA₁ vA₁_tp⟩
  have hB₂ : B₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vB₂, hvB₂, vB₂_tp, rfl⟩
  have hB₂A : cubicalUHomSeq[0].disp A₂ ≫ B₂ ∈ I.ofType (Γ₂.snoc (by get_elem_tactic) A₂) 0 (.el (.bvar 1)) :=
    I.mem_ofType_wk (by get_elem_tactic) hB₂
  let Arr : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := fibUAtPi (fibUAt.{0, 4}.disp A₂ ≫ B₂)
  have hArr : Arr ∈ I.ofType Γ₂ 0 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) :=
    I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, cubicalUHomSeq[0].disp A₂ ≫ B₂, hB₂A, (cubicalPolyPi00_Pi _).symm⟩
  let Γ_f := Γ₂.snoc (by get_elem_tactic) Arr
  let dF : Γ_f.1 ⟶ Γ₂.1 := cubicalUHomSeq[0].disp Arr
  let B_f : Γ_f.1 ⟶ cubicalUHomSeq[0].Ty := dF ≫ B₂
  let f_f : Γ_f.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var Arr
  let Γ_fb := Γ_f.snoc (by get_elem_tactic) B_f
  let dB : Γ_fb.1 ⟶ Γ_f.1 := cubicalUHomSeq[0].disp B_f
  let A_fb : Γ_fb.1 ⟶ cubicalUHomSeq[0].Ty := dB ≫ dF ≫ A₂
  let B_fb : Γ_fb.1 ⟶ cubicalUHomSeq[0].Ty := dB ≫ B_f
  let f_fb : Γ_fb.1 ⟶ cubicalUHomSeq[0].Tm := dB ≫ f_f
  let b_fb : Γ_fb.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var B_f
  have hA_f : dF ≫ A₂ ∈ I.ofType Γ_f 0 (.el (.bvar 2)) := I.mem_ofType_wk (by get_elem_tactic) hA₂
  have hB_f : B_f ∈ I.ofType Γ_f 0 (.el (.bvar 1)) := I.mem_ofType_wk (by get_elem_tactic) hB₂
  have hA_fb : A_fb ∈ I.ofType Γ_fb 0 (.el (.bvar 3)) := I.mem_ofType_wk (by get_elem_tactic) hA_f
  have hB_fb : B_fb ∈ I.ofType Γ_fb 0 (.el (.bvar 2)) := I.mem_ofType_wk (by get_elem_tactic) hB_f
  have hf_f : f_f ∈ I.ofTerm Γ_f 0 (.bvar 0) := ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) Arr
  have hf_fb : f_fb ∈ I.ofTerm Γ_fb 0 (.bvar 1) := ua_mem_ofTerm_bvar_succ I (l' := 0) (by get_elem_tactic) B_f hf_f
  have hb_fb : b_fb ∈ I.ofTerm Γ_fb 0 (.bvar 0) := ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) B_f
  have hFib := ua_fibUAtFiber_mem_ofType I
    (fibUAtIsEquiv_fb_tp (dF ≫ A₂) B_f f_f (fibUAtEquiv_f_tp A₂ B₂))
    (cubicalUHomSeq[0].var_tp B_f) hA_fb hB_fb hf_fb hb_fb
  have hContr := ua_fibUAtIsContr_mem_ofType I hFib
  have hBody : fibUAtPi (fibUAtIsContr _) ∈ I.ofType Γ_f 0 (.pi 0 0 (.el (.bvar 1)) (cubicalIsContrExpr (cubicalFiberExpr χ))) :=
    I.mem_ofType_pi.2 ⟨rfl, B_f, hB_f, _, hContr, (cubicalPolyPi00_Pi _).symm⟩
  exact I.mem_ofType_sigma.2 ⟨rfl, Arr, hArr, _, hBody, (cubicalPolySig00_Sig _).symm⟩

attribute [local irreducible] fibUAtEquiv in
/-- `CubicalUaCtx.T₀` is the semantic interpretation of `cubicalUaExpr` under any
    interpretation into `Cubical.cubicalUHomSeq`. -/
theorem cubicalUaT₀_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq) :
    CubicalUaCtx.T₀ ∈ I.ofType cubicalUHomSeq.nilCObj 1 (cubicalUaExpr χ) := by
  open CubicalUaCtx in
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hEq₂ : Eq₂ ∈ I.ofType Γ₂ 0 (cubicalEquivExpr χ) := ua_Eq₂_mem_ofType I
  have hU₃ : (cubicalUHomSeq.homSucc 0).wkU Γ₃.1 ∈ I.ofType Γ₃ 1 (.univ 0) :=
    I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvA₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hvA₂ : vA₂ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := ua_mem_ofTerm_bvar_succ I (l' := 1) (by get_elem_tactic) Bty₁ hvA₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := ua_mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hvA₃ : vA₃ ∈ I.ofTerm Γ₃ 1 (.bvar 2) := ua_mem_ofTerm_bvar_succ I (l' := 0) (by get_elem_tactic) Eq₂ hvA₂
  have hvB₃ : vB₃ ∈ I.ofTerm Γ₃ 1 (.bvar 1) := ua_mem_ofTerm_bvar_succ I (l' := 0) (by get_elem_tactic) Eq₂ hvB₂
  have hK₃ : K₃ ∈ I.ofType Γ₃ 1 (.Id (.univ 0) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨(cubicalUHomSeq.homSucc 0).wkU Γ₃.1, hU₃, vA₃, hvA₃, vB₃, hvB₃, vA₃_tp, vB₃_tp, rfl⟩
  have hT₂ : T₂ ∈ I.ofType Γ₂ 1 (.pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1))) :=
    I.mem_ofType_pi.2 ⟨rfl, Eq₂, hEq₂, K₃, hK₃, rfl⟩
  have hT₁ : T₁ ∈ I.ofType Γ₁ 1 (.pi 1 1 (.univ 0)
      (.pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1)))) :=
    I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, T₂, hT₂, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, T₁, hT₁, rfl⟩

end SynthBridge

end

end Cubical
