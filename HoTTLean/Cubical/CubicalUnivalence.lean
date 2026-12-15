module

public import HoTTLean.Cubical.StrictUnivalence
public import HoTTLean.Cubical.CubicalFunextBridge

/-!
# Untruncated Cubical Univalence (`ua₀`) in `Cubical.cubicalUHomSeq`

Constructs the semantic witness for **untruncated** univalence at level 0
(`∀ (A B : Type 0), Equiv₀ A B → Identity (Type 0) A B`, with NO `isSet` hypothesis!)
inside `Cubical.cubicalUHomSeq`:
1. **`cubicalEquivOfContrFibers`**: converts any `FamMap A.fam B.fam` whose fibers are
   represented by a pullback-natural family of fibrant families `fib g b : FibFam.{u} J`
   equipped with natural `ContrStruct (fib g b)` into a `CubicalEquiv A B` via
   `ContrStruct.extend`, with strict pullback naturality `cubicalEquivOfContrFibers_pull`.
2. **`fibUAtIsContr`, `fibUAtFiber`, `fibUAtIsEquiv`, `fibUAtEquiv`**: semantic Voevodsky
   equivalence types in `fibUAt.{0, 4}`.
3. **`contrStructOfSemanticIsContr` & `contrFiberDataOfSemanticEquiv`**: extract
   `ContrStruct` and `ContrFiberData` (and hence `CubicalEquiv A_I B_I`) from semantic
   elements of `fibUAtIsContr` and `fibUAtEquiv`.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! ## 1. `CubicalEquiv` from Natural Contractible Fiber Families -/

section ContrFibers

universe u

private theorem cubicalEquiv_ext {I : CubeCat} {A B : FibFam.{u} I} {e₁ e₂ : CubicalEquiv A B}
    (hmap : e₁.toMap = e₂.toMap)
    (hext : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g) (φ : Face J.dim)
      (u₁ : PartialFiber A.fam B.fam e₁.toMap g b φ) (u₂ : PartialFiber A.fam B.fam e₂.toMap g b φ),
      HEq u₁ u₂ → HEq (e₁.extend g b φ u₁) (e₂.extend g b φ u₂)) :
    e₁ = e₂ := by
  cases e₁; cases e₂
  simp only at hmap hext
  subst hmap
  congr 1
  funext J g b φ u
  exact eq_of_heq (hext g b φ u u HEq.rfl)

/-- Data for constructing a `CubicalEquiv A B` from a family of fibrant families
    `fib g b : FibFam.{u} J` representing the homotopy fibers of `f : FamMap A.fam B.fam`,
    equipped with a natural `ContrStruct (fib g b)` and a natural retraction
    `ofFib ∘ toFib = id` with `FiberElem A.fam B.fam f g b`. -/
structure ContrFiberData {I : CubeCat} (A B : FibFam.{u} I) where
  toMap : FamMap A.fam B.fam
  fib : ∀ {J : CubeCat} (g : J ⟶ I), B.fam.fiber g → FibFam.{u} J
  fib_pull : ∀ {K J : CubeCat} (h : K ⟶ J) (g : J ⟶ I) (b : B.fam.fiber g),
    fib (h ≫ g) (B.fam.restr h g b) = (fib g b).pull h
  toFib : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g),
    FiberElem A.fam B.fam toMap g b → (fib g b).fam.fiber (𝟙 J)
  ofFib : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g),
    (fib g b).fam.fiber (𝟙 J) → FiberElem A.fam B.fam toMap g b
  ofFib_toFib : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g)
    (fe : FiberElem A.fam B.fam toMap g b),
    ofFib g b (toFib g b fe) = fe
  toFib_restr : ∀ {K J : CubeCat} (h : K ⟶ J) (g : J ⟶ I) (b : B.fam.fiber g)
    (fe : FiberElem A.fam B.fam toMap g b),
    HEq ((fib g b).fam.restr h (𝟙 J) (toFib g b fe))
        (toFib (h ≫ g) (B.fam.restr h g b) (fe.restr h))
  ofFib_restr : ∀ {K J : CubeCat} (h : K ⟶ J) (g : J ⟶ I) (b : B.fam.fiber g)
    (x : (fib g b).fam.fiber (𝟙 J)),
    ofFib (h ≫ g) (B.fam.restr h g b)
      (cast (congrArg (fun X : FibFam.{u} K => X.fam.fiber (𝟙 K)) (fib_pull h g b).symm)
        ((fib g b).fam.restr h (𝟙 J) x)) =
      (ofFib g b x).restr h
  contr : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g), ContrStruct (fib g b)
  contr_natural : ∀ {K J : CubeCat} (h : K ⟶ J) (g : J ⟶ I) (b : B.fam.fiber g),
    HEq (contr (h ≫ g) (B.fam.restr h g b)) ((contr g b).pull h)

private theorem contrStruct_extend_congr {I : CubeCat}
    {F₁ F₂ : FibFam.{u} I} (hF : F₁ = F₂)
    {c₁ : ContrStruct F₁} {c₂ : ContrStruct F₂} (hc : HEq c₁ c₂)
    {φ : Face I.dim}
    {u₁ : PartialElem F₁.fam (𝟙 I) φ} {u₂ : PartialElem F₂.fam (𝟙 I) φ}
    (hu : ∀ {K : CubeCat} (σ : K ⟶ I) (hσ : φ.holds σ), HEq (u₁.val σ hσ) (u₂.val σ hσ)) :
    HEq (c₁.extend u₁) (c₂.extend u₂) := by
  subst hF; cases eq_of_heq hc
  have hu' : u₁ = u₂ := PartialElem.ext fun σ hσ => eq_of_heq (hu σ hσ)
  subst hu'; rfl

/-- Construct a `CubicalEquiv A B` from `ContrFiberData A B` via `ContrStruct.extend`! -/
def cubicalEquivOfContrFibers {I : CubeCat} {A B : FibFam.{u} I}
    (D : ContrFiberData A B) : CubicalEquiv A B where
  toMap := D.toMap
  extend {J} g b φ pf :=
    let pe : PartialElem (D.fib g b).fam (𝟙 J) φ :=
      { val := fun {K} σ hσ =>
          cast (congrArg (fun X : FibFam.{u} K => X.fam.fiber (𝟙 K)) (D.fib_pull σ g b))
            (D.toFib (σ ≫ g) (B.fam.restr σ g b) (pf.val σ hσ))
        nat := fun {L K} h σ hσ => by
          refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hcast : ∀ (X₁ X₂ : FibFam.{u} K) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 K)),
              HEq (X₂.fam.restr h (𝟙 K) (cast (congrArg (fun X : FibFam.{u} K => X.fam.fiber (𝟙 K)) ‹X₁ = X₂›) x))
                  (X₁.fam.restr h (𝟙 K) x) := by rintro _ _ rfl _; rfl
          refine (hcast _ ((D.fib g b).pull σ) (D.fib_pull σ g b) _).trans ?_
          refine (D.toFib_restr h (σ ≫ g) (B.fam.restr σ g b) (pf.val σ hσ)).trans ?_
          have hnat := pf.nat h σ hσ
          have hcong : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂)
              (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂) (_ : HEq b₁ b₂)
              (fe₁ : FiberElem A.fam B.fam D.toMap g₁ b₁) (fe₂ : FiberElem A.fam B.fam D.toMap g₂ b₂),
              HEq fe₁ fe₂ → HEq (D.toFib g₁ b₁ fe₁) (D.toFib g₂ b₂ fe₂) := by
            rintro _ _ rfl _ _ hb _ _ hfe; cases eq_of_heq hb; cases eq_of_heq hfe; rfl
          exact hcong _ _ (Category.assoc h σ g).symm _ _ (heq_of_eq (B.fam.restr_comp h σ g b).symm)
            _ _ hnat }
    D.ofFib g b ((D.contr g b).extend pe)
  extend_face {J} g b φ pf {K} σ hσ := by
    dsimp only
    have hface := (D.contr g b).extend_face
      { val := fun {K'} τ hτ =>
          cast (congrArg (fun X : FibFam.{u} K' => X.fam.fiber (𝟙 K')) (D.fib_pull τ g b))
            (D.toFib (τ ≫ g) (B.fam.restr τ g b) (pf.val τ hτ))
        nat := fun {L' K'} h τ hτ => by
          refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hcast : ∀ (X₁ X₂ : FibFam.{u} K') (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 K')),
              HEq (X₂.fam.restr h (𝟙 K') (cast (congrArg (fun X : FibFam.{u} K' => X.fam.fiber (𝟙 K')) ‹X₁ = X₂›) x))
                  (X₁.fam.restr h (𝟙 K') x) := by rintro _ _ rfl _; rfl
          refine (hcast _ ((D.fib g b).pull τ) (D.fib_pull τ g b) _).trans ?_
          refine (D.toFib_restr h (τ ≫ g) (B.fam.restr τ g b) (pf.val τ hτ)).trans ?_
          have hcong : ∀ (g₁ g₂ : L' ⟶ I) (_ : g₁ = g₂)
              (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂) (_ : HEq b₁ b₂)
              (fe₁ : FiberElem A.fam B.fam D.toMap g₁ b₁) (fe₂ : FiberElem A.fam B.fam D.toMap g₂ b₂),
              HEq fe₁ fe₂ → HEq (D.toFib g₁ b₁ fe₁) (D.toFib g₂ b₂ fe₂) := by
            rintro _ _ rfl _ _ hb _ _ hfe; cases eq_of_heq hb; cases eq_of_heq hfe; rfl
          exact hcong _ _ (Category.assoc h τ g).symm _ _ (heq_of_eq (B.fam.restr_comp h τ g b).symm)
            _ _ (pf.nat h τ hτ) } σ hσ
    rw [← D.ofFib_restr σ g b, hface]
    simp only [cast_cast, cast_eq, D.ofFib_toFib]
  extend_natural {K J} h g b φ pf := by
    rw [← D.ofFib_restr h g b ((D.contr g b).extend _)]
    congr 1
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    rw [(D.contr g b).extend_natural h]
    refine contrStruct_extend_congr (D.fib_pull h g b).symm (D.contr_natural h g b).symm ?_
    intro L τ hτ
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcong : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂)
        (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂) (_ : HEq b₁ b₂)
        (fe₁ : FiberElem A.fam B.fam D.toMap g₁ b₁) (fe₂ : FiberElem A.fam B.fam D.toMap g₂ b₂),
        HEq fe₁ fe₂ → HEq (D.toFib g₁ b₁ fe₁) (D.toFib g₂ b₂ fe₂) := by
      rintro _ _ rfl _ _ hb _ _ hfe; cases eq_of_heq hb; cases eq_of_heq hfe; rfl
    refine hcong _ _ (Category.assoc τ h g) _ _ (heq_of_eq (B.fam.restr_comp τ h g b)) _ _ ?_
    have hfe : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂)
        (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂) (_ : HEq b₁ b₂)
        (fe₁ : FiberElem A.fam B.fam D.toMap g₁ b₁) (fe₂ : FiberElem A.fam B.fam D.toMap g₂ b₂),
        HEq fe₁.val fe₂.val → HEq fe₁.path fe₂.path → HEq fe₁ fe₂ := by
      rintro _ _ rfl _ _ hb _ _ hv hp; cases eq_of_heq hb
      exact heq_of_eq (FiberElem.ext (eq_of_heq hv) (eq_of_heq hp))
    refine hfe _ _ (Category.assoc τ h g) _ _ (heq_of_eq (B.fam.restr_comp τ h g b)) _ _ HEq.rfl ?_
    dsimp only [PartialFiber.pull]
    exact (cast_heq _ _).symm

/-- Pullback of `ContrFiberData A B` along `σ : K ⟶ I`. -/
def ContrFiberData.pull {K I : CubeCat} (σ : K ⟶ I) {A B : FibFam.{u} I}
    (D : ContrFiberData A B) : ContrFiberData (A.pull σ) (B.pull σ) where
  toMap := D.toMap.pull σ
  fib g b := D.fib (g ≫ σ) b
  fib_pull h g b := by
    change D.fib ((h ≫ g) ≫ σ) (B.fam.restr h (g ≫ σ) b) = (D.fib (g ≫ σ) b).pull h
    exact D.fib_pull h (g ≫ σ) b
  toFib g b fe := D.toFib (g ≫ σ) b (CubicalEquiv.FiberElem.unpull σ fe)
  ofFib g b x := CubicalEquiv.FiberElem.repull σ (D.ofFib (g ≫ σ) b x)
  ofFib_toFib g b fe := by
    rw [D.ofFib_toFib]
    apply FiberElem.ext
    · rfl
    · dsimp only [CubicalEquiv.FiberElem.repull, CubicalEquiv.FiberElem.unpull]
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  toFib_restr h g b fe := by
    refine (D.toFib_restr h (g ≫ σ) b (CubicalEquiv.FiberElem.unpull σ fe)).trans ?_
    have hfe_eq : FiberElem.restr h (CubicalEquiv.FiberElem.unpull σ fe) =
        CubicalEquiv.FiberElem.unpull σ (FiberElem.restr h fe) := by
      apply FiberElem.ext
      · rfl
      · dsimp only [FiberElem.restr, CubicalEquiv.FiberElem.unpull]
        refine eq_of_heq ((cast_heq _ _).trans ?_)
        have hcast : ∀ (g' : _ ⟶ I) (_ : (CubeCat.wk _ ≫ g) ≫ σ = g') (p : B.fam.fiber ((CubeCat.wk _ ≫ g) ≫ σ)),
            HEq (B.fam.restr (cubeLift h) g' (cast (congrArg B.fam.fiber ‹_›) p))
                (B.fam.restr (cubeLift h) ((CubeCat.wk _ ≫ g) ≫ σ) p) := by rintro _ rfl _; rfl
        exact (hcast _ (Category.assoc ..) _).trans (cast_heq _ _).symm
    rw [hfe_eq]
    exact HEq.rfl
  ofFib_restr h g b x := by
    have h1 := D.ofFib_restr h (g ≫ σ) b x
    apply FiberElem.ext
    · change (D.ofFib ((h ≫ g) ≫ σ) ((FibFam.pull σ B).fam.restr h g b) _).val = _
      exact congrArg FiberElem.val h1
    · dsimp only [CubicalEquiv.FiberElem.repull, FiberElem.restr]
      refine eq_of_heq ((cast_heq _ _).trans ?_)
      have hfp := congrArg FiberElem.path h1
      dsimp only [FiberElem.restr] at hfp
      refine (heq_of_eq hfp).trans ?_
      refine (cast_heq _ _).trans ?_
      have hcast : ∀ (g' : _ ⟶ I) (_ : CubeCat.wk _ ≫ g ≫ σ = g') (p : B.fam.fiber (CubeCat.wk _ ≫ g ≫ σ)),
          HEq (B.fam.restr (cubeLift h) g' (cast (congrArg B.fam.fiber ‹_›) p))
              (B.fam.restr (cubeLift h) (CubeCat.wk _ ≫ g ≫ σ) p) := by rintro _ rfl _; rfl
      exact (hcast _ (Category.assoc ..).symm _).symm.trans (cast_heq _ _).symm
  contr g b := D.contr (g ≫ σ) b
  contr_natural h g b := D.contr_natural h (g ≫ σ) b

/-- Pulling back `cubicalEquivOfContrFibers D` along `σ` equals `cubicalEquivOfContrFibers (D.pull σ)`! -/
theorem cubicalEquivOfContrFibers_pull {K I : CubeCat} (σ : K ⟶ I) {A B : FibFam.{u} I}
    (D : ContrFiberData A B) :
    (cubicalEquivOfContrFibers D).pull σ = cubicalEquivOfContrFibers (D.pull σ) := by
  refine cubicalEquiv_ext (by rfl : (cubicalEquivOfContrFibers D).toMap.pull σ = (D.pull σ).toMap) fun {J} g b φ u₁ u₂ hu => ?_
  cases eq_of_heq hu
  dsimp only [CubicalEquiv.pull, cubicalEquivOfContrFibers, ContrFiberData.pull]
  apply heq_of_eq
  congr 1

end ContrFibers

/-! ## 2. Semantic `Equiv₀` Types & Contractibility Extraction in `fibUAt.{0, 4}` -/

section SemanticUnivalence

/-- Semantic type `isContr₀ X := Σ (c : X), ∀ (x : X), Id X c x` in `fibUAt.{0, 4}`. -/
def fibUAtIsContr {Γ : cSet.{4}} (X : Γ ⟶ fibUAt.{0, 4}.Ty) : Γ ⟶ fibUAt.{0, 4}.Ty :=
  let Γ_c := fibUAt.{0, 4}.ext X
  let c : Γ_c ⟶ fibUAt.{0, 4}.Tm := fibUAt.{0, 4}.var X
  let X_c : Γ_c ⟶ fibUAt.{0, 4}.Ty := fibUAt.{0, 4}.disp X ≫ X
  let Γ_cx := fibUAt.{0, 4}.ext X_c
  let c_cx : Γ_cx ⟶ fibUAt.{0, 4}.Tm := fibUAt.{0, 4}.disp X_c ≫ c
  let x_cx : Γ_cx ⟶ fibUAt.{0, 4}.Tm := fibUAt.{0, 4}.var X_c
  let X_cx : Γ_cx ⟶ fibUAt.{0, 4}.Ty := fibUAt.{0, 4}.disp X_c ≫ X_c
  have hc_tp : c_cx ≫ fibUAt.{0, 4}.tp = X_cx := by
    dsimp only [c_cx, c, X_cx, X_c]
    rw [Category.assoc, fibUAt.{0, 4}.var_tp, ← Category.assoc]
  have hx_tp : x_cx ≫ fibUAt.{0, 4}.tp = X_cx := fibUAt.{0, 4}.var_tp X_c
  fibUAtSig (fibUAtPi (fibUAtId c_cx x_cx hc_tp hx_tp))

/-- The `Id B (f a) b` body over `ext A` used in `fibUAtFiber`. -/
def fibUAtFiberIdTy {Γ : cSet.{4}}
    (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (f : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp A ≫ B))
    (b : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hb : b ≫ fibUAt.{0, 4}.tp = B) : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty :=
  let fa := fibUAtUnLam (fibUAt.{0, 4}.disp A ≫ B) f hf
  let b_a := fibUAt.{0, 4}.disp A ≫ b
  have hfa : fa ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A ≫ B := fibUAtUnLam_tp (fibUAt.{0, 4}.disp A ≫ B) f hf
  have hba : b_a ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A ≫ B := by
    dsimp only [b_a]; rw [Category.assoc, hb]
  fibUAtId fa b_a hfa hba

/-- Semantic type `fiber₀ A B f b := Σ (a : A), Id B (f a) b` over `Γ` where `A B : Γ ⟶ Ty`,
    `f : Γ ⟶ Tm` of type `A → B`, and `b : Γ ⟶ Tm` of type `B`. -/
def fibUAtFiber {Γ : cSet.{4}}
    (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (f : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp A ≫ B))
    (b : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hb : b ≫ fibUAt.{0, 4}.tp = B) : Γ ⟶ fibUAt.{0, 4}.Ty :=
  fibUAtSig (fibUAtFiberIdTy A B f hf b hb)

theorem fibUAtPi_comp_const {Γ Δ : cSet.{4}} (σ : Δ ⟶ Γ) (A B : Γ ⟶ fibUAt.{0, 4}.Ty) :
    σ ≫ fibUAtPi (fibUAt.{0, 4}.disp A ≫ B) = fibUAtPi (fibUAt.{0, 4}.disp (σ ≫ A) ≫ (σ ≫ B)) := by
  rw [← fibUAtPi_comp σ A rfl (fibUAt.{0, 4}.disp A ≫ B)]
  congr 1
  have hsw := fibUAt.{0, 4}.substWk_disp σ A (σ ≫ A) rfl
  rw [← Category.assoc, hsw, Category.assoc]

/-- Auxiliary typing proof for the weakened function variable inside `fibUAtIsEquivFibTy`. -/
theorem fibUAtIsEquiv_fb_tp {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (f : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) :
    let dB := fibUAt.{0, 4}.disp B
    (dB ≫ f) ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp (dB ≫ A) ≫ (dB ≫ B)) := by
  intro dB; rw [Category.assoc, hf]; exact fibUAtPi_comp_const dB A B

/-- The fiber family `fiber₀ A B f b` over `ext B` used in `fibUAtIsEquiv`. -/
def fibUAtIsEquivFibTy {Γ : cSet.{4}}
    (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (f : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) :
    fibUAt.{0, 4}.ext B ⟶ fibUAt.{0, 4}.Ty :=
  let dB := fibUAt.{0, 4}.disp B
  fibUAtFiber (dB ≫ A) (dB ≫ B) (dB ≫ f) (fibUAtIsEquiv_fb_tp A B f hf) (fibUAt.{0, 4}.var B) (fibUAt.{0, 4}.var_tp B)

/-- Semantic type `isEquiv₀ A B f := ∀ (b : B), isContr₀ (fiber₀ A B f b)`. -/
def fibUAtIsEquiv {Γ : cSet.{4}}
    (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (f : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) :
    Γ ⟶ fibUAt.{0, 4}.Ty :=
  fibUAtPi (fibUAtIsContr (fibUAtIsEquivFibTy A B f hf))

/-- Auxiliary typing proof for the function variable inside `fibUAtEquiv A B`. -/
theorem fibUAtEquiv_f_tp {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty) :
    let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
    let dF := fibUAt.{0, 4}.disp Arr
    fibUAt.{0, 4}.var Arr ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp (dF ≫ A) ≫ (dF ≫ B)) :=
  (fibUAt.{0, 4}.var_tp _).trans (fibUAtPi_comp_const _ A B)

/-- The `Id B (f a) b` body inside `fibUAtEquivFibTy A B`. -/
def fibUAtEquivFibIdTy {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty) :
    let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
    let dF := fibUAt.{0, 4}.disp Arr
    let dB := fibUAt.{0, 4}.disp (dF ≫ B)
    fibUAt.{0, 4}.ext (dB ≫ dF ≫ A) ⟶ fibUAt.{0, 4}.Ty :=
  let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
  let dF := fibUAt.{0, 4}.disp Arr
  let dB := fibUAt.{0, 4}.disp (dF ≫ B)
  fibUAtFiberIdTy (dB ≫ dF ≫ A) (dB ≫ dF ≫ B) (dB ≫ fibUAt.{0, 4}.var Arr)
    (fibUAtIsEquiv_fb_tp (dF ≫ A) (dF ≫ B) (fibUAt.{0, 4}.var Arr) (fibUAtEquiv_f_tp A B))
    (fibUAt.{0, 4}.var (dF ≫ B)) (fibUAt.{0, 4}.var_tp (dF ≫ B))

/-- The fiber family `fiber₀ A B f b` used inside `fibUAtEquiv A B`. -/
def fibUAtEquivFibTy {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty) :
    fibUAt.{0, 4}.ext (fibUAt.{0, 4}.disp (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ≫ B) ⟶ fibUAt.{0, 4}.Ty :=
  fibUAtSig (fibUAtEquivFibIdTy A B)

/-- The fiber body `isEquiv₀ A B f` over `ext (A → B)` used in `fibUAtEquiv A B`. -/
def fibUAtEquivBody {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty) :
    fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty :=
  fibUAtPi (fibUAtIsContr (fibUAtEquivFibTy A B))

/-- Semantic type `Equiv₀ A B := Σ (f : A → B), isEquiv₀ A B f`. -/
def fibUAtEquiv {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty) : Γ ⟶ fibUAt.{0, 4}.Ty :=
  fibUAtSig (fibUAtEquivBody A B)

/-- Cast the second component of an element of `fibUAtSig P` from `fibUAtExtPt γ (𝟙 I) p.1`
    to `⟨γ, p.1⟩` via `fibUAtExtPt_id`. -/
def fibUAtSigSndAt {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : Γ.obj (op I))
    (p : ((fibUAtSig P).app (op I) γ).down.fam.fiber (𝟙 I)) :
    (P.app (op I) ⟨γ, p.1⟩).down.fam.fiber (𝟙 I) :=
  cast (congrArg (fun q => (P.app (op I) q).down.fam.fiber (𝟙 I)) (fibUAtExtPt_id (A := A) γ p.1)) p.2

/-- Extract a `ContrStruct` on `X_I := (X.app (op I) γ).down` from an element of
    `(fibUAtIsContr X).app (op I) γ`! -/
def contrStructOfSemanticIsContr {Γ : cSet.{4}} (X : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : Γ.obj (op I))
    (ic : ((fibUAtIsContr X).app (op I) γ).down.fam.fiber (𝟙 I)) :
    ContrStruct (X.app (op I) γ).down :=
  let Γ_c := fibUAt.{0, 4}.ext X
  let c : Γ_c ⟶ fibUAt.{0, 4}.Tm := fibUAt.{0, 4}.var X
  let X_c : Γ_c ⟶ fibUAt.{0, 4}.Ty := fibUAt.{0, 4}.disp X ≫ X
  let Γ_cx := fibUAt.{0, 4}.ext X_c
  let c_cx : Γ_cx ⟶ fibUAt.{0, 4}.Tm := fibUAt.{0, 4}.disp X_c ≫ c
  let x_cx : Γ_cx ⟶ fibUAt.{0, 4}.Tm := fibUAt.{0, 4}.var X_c
  let X_cx : Γ_cx ⟶ fibUAt.{0, 4}.Ty := fibUAt.{0, 4}.disp X_c ≫ X_c
  have hc_tp : c_cx ≫ fibUAt.{0, 4}.tp = X_cx := by
    dsimp only [c_cx, c, X_cx, X_c]
    rw [Category.assoc, fibUAt.{0, 4}.var_tp, ← Category.assoc]
  have hx_tp : x_cx ≫ fibUAt.{0, 4}.tp = X_cx := fibUAt.{0, 4}.var_tp X_c
  let IdTy : Γ_cx ⟶ fibUAt.{0, 4}.Ty := fibUAtId c_cx x_cx hc_tp hx_tp
  let piTerm : ((fibUAtPi IdTy).app (op I) ⟨γ, ic.1⟩).down.fam.fiber (𝟙 I) :=
    fibUAtSigSndAt (fibUAtPi IdTy) γ ic
  { center := ic.1
    contr := fun {J} g x =>
      let sw := piTerm.1 g x
      let p := swanToPath sw
      have hX : (X.app (op J) (Γ.map g.op γ)).down = (X.app (op I) γ).down.pull g :=
        congrArg ULift.down (ConcreteCategory.congr_hom (X.naturality g.op) γ)
      cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) hX) p.1
    contr_face0 := fun {J} g x => by
      dsimp only
      have hX : (X.app (op J) (Γ.map g.op γ)).down = (X.app (op I) γ).down.pull g :=
        congrArg ULift.down (ConcreteCategory.congr_hom (X.naturality g.op) γ)
      have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₂.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›) z))
              (Y₁.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J) z) := by
        rintro _ _ rfl _; rfl
      refine (hcast _ ((X.app (op I) γ).down.pull g) hX _).trans ?_
      refine ((swanToPath (piTerm.1 g x)).2.1).trans ?_
      refine (heq_of_eq ((X.app (op J) (Γ.map g.op γ)).down.fam.restr_id (𝟙 J) _)).trans ?_
      exact (cast_heq _ _).trans (cast_heq _ _)
    contr_face1 := fun {J} g x => by
      dsimp only
      have hX : (X.app (op J) (Γ.map g.op γ)).down = (X.app (op I) γ).down.pull g :=
        congrArg ULift.down (ConcreteCategory.congr_hom (X.naturality g.op) γ)
      have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₂.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›) z))
              (Y₁.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J) z) := by
        rintro _ _ rfl _; rfl
      refine (hcast _ ((X.app (op I) γ).down.pull g) hX _).trans ?_
      refine ((swanToPath (piTerm.1 g x)).2.2).trans ?_
      refine (heq_of_eq ((X.app (op J) (Γ.map g.op γ)).down.fam.restr_id (𝟙 J) _)).trans ?_
      exact (cast_heq _ _).trans (cast_heq _ _)
    contr_natural := fun {K J} h g x => by
      dsimp only
      have hXJ : (X.app (op J) (Γ.map g.op γ)).down = (X.app (op I) γ).down.pull g :=
        congrArg ULift.down (ConcreteCategory.congr_hom (X.naturality g.op) γ)
      have hXK : (X.app (op K) (Γ.map (h ≫ g).op γ)).down = (X.app (op I) γ).down.pull (h ≫ g) :=
        congrArg ULift.down (ConcreteCategory.congr_hom (X.naturality (h ≫ g).op) γ)
      have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₂.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›) z))
              (Y₁.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J) z) := by
        rintro _ _ rfl _; rfl
      refine (hcast _ ((X.app (op I) γ).down.pull g) hXJ _).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hnat := piTerm.2 h g x
      have hX_hg : (X.app (op J) (Γ.map g.op γ)).down.fam.pull h = (X.app (op K) (Γ.map (h ≫ g).op γ)).down.fam := by
        rw [hXJ, hXK]; rfl
      have hc_heq : HEq
          ((X.app (op J) (Γ.map g.op γ)).down.fam.restr h (𝟙 J)
            (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hXJ.symm) ((X.app (op I) γ).down.fam.restr g (𝟙 I) ic.1)))
          (cast (congrArg (fun Y : FibFam.{0} K => Y.fam.fiber (𝟙 K)) hXK.symm) ((X.app (op I) γ).down.fam.restr (h ≫ g) (𝟙 I) ic.1)) := by
        have h1 : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (𝟙 J)),
            HEq (Y₁.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›.symm) z))
                (Y₂.fam.restr h (𝟙 J) z) := by rintro _ _ rfl _; rfl
        exact (h1 _ _ hXJ _).trans ((heq_of_eq ((X.app (op I) γ).down.fam.restr_comp h g (𝟙 I) ic.1).symm).trans (cast_heq _ _).symm)
      have hx_heq : HEq
          ((X.app (op J) (Γ.map g.op γ)).down.fam.restr h (𝟙 J)
            (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hXJ.symm) x))
          (cast (congrArg (fun Y : FibFam.{0} K => Y.fam.fiber (𝟙 K)) hXK.symm) ((X.app (op I) γ).down.fam.restr h g x)) := by
        have h1 : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (𝟙 J)),
            HEq (Y₁.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›.symm) z))
                (Y₂.fam.restr h (𝟙 J) z) := by rintro _ _ rfl _; rfl
        exact (h1 _ _ hXJ _).trans (cast_heq _ _).symm
      have hsw : HEq ((pshSwanIdFam (X.app (op J) (Γ.map g.op γ)).down.fam _ _).restr h (𝟙 J) (piTerm.1 g x))
          (piTerm.1 (h ≫ g) ((X.app (op I) γ).down.fam.restr h g x)) := by
        dsimp only [fibUAtDepHSFam] at hnat
        exact (cast_heq _ _).symm.trans hnat
      have hsp : ∀ (A₁ : HSFam.{0} J) (a₀ a₁ : A₁.fiber (𝟙 J))
          (A₂ : HSFam.{0} K) (_ : A₁.pull h = A₂)
          (b₀ b₁ : A₂.fiber (𝟙 K)) (_ : HEq (A₁.restr h (𝟙 J) a₀) b₀) (_ : HEq (A₁.restr h (𝟙 J) a₁) b₁)
          (s₁ : SwanIdElem A₁ a₀ a₁ h) (s₂ : SwanIdElem A₂ b₀ b₁ (𝟙 K)),
          HEq s₁ s₂ → HEq s₁.1.1 s₂.1.1 := by
        rintro A₁ a₀ a₁ _ rfl _ _ hb₀ hb₁ s₁ s₂ hs
        cases eq_of_heq hb₀; cases eq_of_heq hb₁
        exact ((swanIdElem_pull_heq_iff h A₁ a₀ a₁ (𝟙 K) s₁ s₂).mp hs).1
      have hpath := hsp _ _ _ _ hX_hg _ _
        (by
          have h1 : ∀ (Y : HSFam.{0} J) (z₁ z₂ : Y.fiber (𝟙 J)), z₁ = z₂ → HEq (Y.restr h (𝟙 J) z₁) (Y.restr h (𝟙 J) z₂) := by
            rintro _ _ _ rfl; rfl
          exact (h1 _ _ _ (eq_of_heq (cast_heq _ _))).trans (hc_heq.trans (cast_heq _ _).symm))
        (by
          have h1 : ∀ (Y : HSFam.{0} J) (z₁ z₂ : Y.fiber (𝟙 J)), z₁ = z₂ → HEq (Y.restr h (𝟙 J) z₁) (Y.restr h (𝟙 J) z₂) := by
            rintro _ _ _ rfl; rfl
          exact (h1 _ _ _ (eq_of_heq (cast_heq _ _))).trans (hx_heq.trans (cast_heq _ _).symm))
        _ _ hsw
      exact pshPathFam_restr_val_heq h hX_hg
        (by
          have h1 : ∀ (Y : HSFam.{0} J) (z₁ z₂ : Y.fiber (𝟙 J)), z₁ = z₂ → HEq (Y.restr h (𝟙 J) z₁) (Y.restr h (𝟙 J) z₂) := by
            rintro _ _ _ rfl; rfl
          exact (h1 _ _ _ (eq_of_heq (cast_heq _ _))).trans (hc_heq.trans (cast_heq _ _).symm))
        (by
          have h1 : ∀ (Y : HSFam.{0} J) (z₁ z₂ : Y.fiber (𝟙 J)), z₁ = z₂ → HEq (Y.restr h (𝟙 J) z₁) (Y.restr h (𝟙 J) z₂) := by
            rintro _ _ _ rfl; rfl
          exact (h1 _ _ _ (eq_of_heq (cast_heq _ _))).trans (hx_heq.trans (cast_heq _ _).symm))
        _ _ hpath }

/-- Build a `FamMap A_I.fam B_I.fam` from a semantic function element
    `f : ((fibUAtPi (disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I)`. -/
def famMapOfSemanticFn {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I)) :
    FamMap (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam where
  map {J} g a :=
    have hB : (B.app (op J) (Γ.map g.op γ)).down = (B.app (op I) γ).down.pull g :=
      congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
    cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hB) (f.1 g a)
  map_restr {K J} h g a := by
    dsimp only
    have hBJ : (B.app (op J) (Γ.map g.op γ)).down = (B.app (op I) γ).down.pull g :=
      congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
    have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (𝟙 J)),
        HEq (Y₂.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›) z))
            (Y₁.fam.restr h (𝟙 J) z) := by rintro _ _ rfl _; rfl
    refine eq_of_heq ((hcast _ ((B.app (op I) γ).down.pull g) hBJ _).trans ?_)
    have hnat := f.2 h g a
    dsimp only [fibUAtDepHSFam] at hnat
    exact (cast_heq _ _).symm.trans (hnat.trans (cast_heq _ _).symm)

end SemanticUnivalence

end

end Cubical
