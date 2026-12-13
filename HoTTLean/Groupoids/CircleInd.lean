module

public import HoTTLean.Groupoids.Circle
public import HoTTLean.Groupoids.Funext

/-!
# Dependent Circle Induction and Loop Computation in `GroupoidModel.U.{1, 4}`

This module completes the semantic circle primitives in `GroupoidModel.U.{1, 4}` (which is
definitionally identical to `SetModel.uHomSeq[1]`):

1. `loopPowMor` / `loopMor`: canonical vertical morphisms in `U.{1, 4}.ext circleTy` with
   `extCircleInt = k`, plus `extCircle_hom_ext` and `loopPowMor_comm`.
2. Dependent circle induction `circleIndSection` / `circleIndTm` built by working directly in the
   total groupoid `U.{1, 4}.ext P` and reusing `zpowHom` / `zpowHom_add` / `zpowHom_conj` from
   `Circle.lean` (zero manual `eqToHom` cocycle algebra!), with strict computation on `S1.base`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Model

set_option backward.isDefEq.respectTransparency false

namespace GroupoidModel.Circle

/-! ## Canonical vertical loop morphisms in `U.{1, 4}.ext circleTy` -/

/-- The integer morphism `k : a ⟶ b` in any groupoid `X` equal to `Bℤ`. -/
def bzIntIn {X : Grpd.{1, 1}} (hX : X = Bℤ) (a b : X) (k : Int) : a ⟶ b := by
  subst hX; cases a; cases b; exact ULift.up k

lemma bzHomInt_bzIntIn {X : Grpd.{1, 1}} (hX : X = Bℤ) (a b : X) (k : Int)
    (F : X ⥤ X) (hF : F = eqToHom (hX.trans hX.symm)) (hFid : F = 𝟭 X) :
    bzHomInt hX hX F hF (eqToHom (congrArg (fun H : X ⥤ X => H.obj a) hFid) ≫ bzIntIn hX a b k) = k := by
  subst hX
  rcases a with ⟨⟨⟩⟩
  rcases b with ⟨⟨⟩⟩
  subst hF
  dsimp [bzHomInt, bzIntIn]
  simp only [Category.id_comp]

/-- The vertical morphism `loopPowMor p k : p ⟶ p` in `U.{1, 4}.ext circleTy` covering `𝟙 p.base`
with winding number `k : Int`. -/
def loopPowMor {Γ : Ctx.{4}} (p : U.{1, 4}.ext (circleTy (Γ := Γ))) (k : Int) : p ⟶ p :=
  { base := 𝟙 p.base
    fiber := eqToHom (congrArg (fun H => H.obj p.fiber) ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map_id p.base)) ≫
      bzIntIn (circleTy_obj_eq p.base) p.fiber p.fiber k }

/-- The canonical loop morphism `loopMor p : p ⟶ p` with winding number `1`. -/
def loopMor {Γ : Ctx.{4}} (p : U.{1, 4}.ext (circleTy (Γ := Γ))) : p ⟶ p :=
  loopPowMor p 1

lemma extCircleInt_loopPowMor {Γ : Ctx.{4}} (p : U.{1, 4}.ext (circleTy (Γ := Γ))) (k : Int) :
    extCircleInt (loopPowMor p k) = k :=
  bzHomInt_bzIntIn (circleTy_obj_eq p.base) p.fiber p.fiber k
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map (𝟙 p.base))
    (circleTy_map_eq (𝟙 p.base))
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map_id p.base)

/-- Two morphisms `f g : p ⟶ q` in `U.{1, 4}.ext circleTy` are equal iff they have the same base
and the same winding number `extCircleInt`. -/
lemma extCircle_hom_ext {Γ : Ctx.{4}} {p q : U.{1, 4}.ext (circleTy (Γ := Γ))}
    {f g : p ⟶ q} (hbase : f.base = g.base) (hint : extCircleInt f = extCircleInt g) :
    f = g := by
  refine Functor.Groupoidal.Hom.ext f g hbase ?_
  have haux : ∀ {X Y : Grpd.{1, 1}} (hX : X = Bℤ) (hY : Y = Bℤ)
      (a : X) (b : Y)
      (F G : X ⥤ Y) (hFG : F = G)
      (hF : F = eqToHom (hX.trans hY.symm)) (hG : G = eqToHom (hX.trans hY.symm))
      (m₁ : F.obj a ⟶ b) (m₂ : G.obj a ⟶ b),
      bzHomInt hX hY F hF m₁ = bzHomInt hX hY G hG m₂ →
      m₁ = eqToHom (congrArg (fun H : X ⥤ Y => H.obj a) hFG) ≫ m₂ := by
    rintro _ _ rfl rfl ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ _ rfl rfl _ ⟨k₁⟩ ⟨k₂⟩ h
    dsimp [bzHomInt] at h
    subst h
    exact congrArg ULift.up (Int.zero_add k₁).symm
  exact haux (circleTy_obj_eq p.base) (circleTy_obj_eq q.base) p.fiber q.fiber
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map f.base)
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map g.base)
    (congrArg (toCoreAsSmallEquiv (circleTy (Γ := Γ))).map hbase)
    (circleTy_map_eq f.base) (circleTy_map_eq g.base)
    f.fiber g.fiber hint

lemma loopPowMor_zero {Γ : Ctx.{4}} (p : U.{1, 4}.ext (circleTy (Γ := Γ))) :
    loopPowMor p 0 = 𝟙 p := by
  apply extCircle_hom_ext
  · rfl
  · rw [extCircleInt_loopPowMor, extCircleInt_id]

lemma loopPowMor_add {Γ : Ctx.{4}} (p : U.{1, 4}.ext (circleTy (Γ := Γ))) (k₁ k₂ : Int) :
    loopPowMor p (k₁ + k₂) = loopPowMor p k₁ ≫ loopPowMor p k₂ := by
  apply extCircle_hom_ext
  · change 𝟙 p.base = 𝟙 p.base ≫ 𝟙 p.base; simp
  · rw [extCircleInt_loopPowMor, extCircleInt_comp, extCircleInt_loopPowMor, extCircleInt_loopPowMor]

/-- Naturality of `loopPowMor` along any morphism `f : p ⟶ q` in `U.{1, 4}.ext circleTy`:
`loopPowMor p k ≫ f = f ≫ loopPowMor q k`. -/
lemma loopPowMor_comm {Γ : Ctx.{4}} {p q : U.{1, 4}.ext (circleTy (Γ := Γ))}
    (f : p ⟶ q) (k : Int) :
    loopPowMor p k ≫ f = f ≫ loopPowMor q k := by
  apply extCircle_hom_ext
  · change 𝟙 p.base ≫ f.base = f.base ≫ 𝟙 q.base; simp
  · rw [extCircleInt_comp, extCircleInt_comp, extCircleInt_loopPowMor, extCircleInt_loopPowMor]
    omega

/-- The section `secBase : Γ ⟶ U.{1, 4}.ext circleTy` picking `circleBase`. -/
abbrev secBase {Γ : Ctx.{4}} : Γ ⟶ U.{1, 4}.ext (circleTy (Γ := Γ)) :=
  U.{1, 4}.sec circleTy circleBase circleBase_tp

lemma extCircleInt_secBase_map {Γ : Ctx.{4}} {x y : Γ} (g : x ⟶ y) :
    extCircleInt ((secBase (Γ := Γ)).map g) = 0 := by
  have hvar := UnstructuredUniverse.sec_var U.{1, 4} (circleTy (Γ := Γ)) circleBase circleBase_tp
  have hvar_eq : toCoreAsSmallEquiv (U.{1, 4}.var (circleTy (Γ := Γ))) =
      Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ))) := by
    dsimp [U, GroupoidModel.U.var]; exact Equiv.apply_symm_apply _ _
  have hcomp_eq : (secBase (Γ := Γ) : Γ ⥤ _) ⋙
      Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ))) =
      toCoreAsSmallEquiv (circleBase (Γ := Γ)) :=
    (congrArg ((secBase (Γ := Γ) : Γ ⥤ _) ⋙ ·) hvar_eq).symm.trans
      ((toCoreAsSmallEquiv_apply_comp_left secBase (U.{1, 4}.var circleTy)).symm.trans
        (congrArg toCoreAsSmallEquiv hvar))
  have hm := Functor.congr_hom hcomp_eq g
  dsimp only [Functor.comp_map] at hm
  have hconst_eq : toCoreAsSmallEquiv (circleBase (Γ := Γ)) =
      (Functor.const ↑Γ).obj (⟨Bℤ, bzPt⟩ : PGrpd.{1, 1}) :=
    Equiv.apply_symm_apply _ _
  have hconst := Functor.congr_hom hconst_eq g
  have hP : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ)))).obj
      ((secBase (Γ := Γ) : Γ ⥤ _).obj x) = ⟨Bℤ, bzPt⟩ :=
    (Functor.congr_obj hcomp_eq x).trans (Functor.congr_obj hconst_eq x)
  have hQ : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ)))).obj
      ((secBase (Γ := Γ) : Γ ⥤ _).obj y) = ⟨Bℤ, bzPt⟩ :=
    (Functor.congr_obj hcomp_eq y).trans (Functor.congr_obj hconst_eq y)
  have haux : ∀ {P Q : PGrpd.{1, 1}} (hP : P = ⟨Bℤ, bzPt⟩) (hQ : Q = ⟨Bℤ, bzPt⟩)
      (f : P ⟶ Q) (hf : f = eqToHom hP ≫ 𝟙 (⟨Bℤ, bzPt⟩ : PGrpd.{1, 1}) ≫ eqToHom hQ.symm)
      (hF : f.base = eqToHom ((congrArg Functor.Grothendieck.base hP).trans
        (congrArg Functor.Grothendieck.base hQ).symm)),
      bzHomInt (congrArg Functor.Grothendieck.base hP)
        (congrArg Functor.Grothendieck.base hQ) f.base hF f.fiber = 0 := by
    rintro _ _ rfl rfl _ rfl _; rfl
  exact haux hP hQ
    ((Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ)))).map
      ((secBase (Γ := Γ) : Γ ⥤ _).map g))
    (hm.trans ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) hconst).trans (by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl)))
    (circleTy_map_eq ((secBase (Γ := Γ) : Γ ⥤ _).map g).base)

/-- Every object `p : U.{1, 4}.ext circleTy` is equal to `secBase.obj p.base`. -/
lemma extCircle_obj_eq_secBase {Γ : Ctx.{4}} (p : U.{1, 4}.ext (circleTy (Γ := Γ))) :
    p = (secBase (Γ := Γ)).obj p.base := by
  have hdisp := UnstructuredUniverse.sec_disp U.{1, 4} (circleTy (Γ := Γ)) circleBase circleBase_tp
  have hbase : ((secBase (Γ := Γ)).obj p.base).base = p.base := Functor.congr_obj hdisp p.base
  cases p with
  | mk pb pf =>
    change ((secBase (Γ := Γ)).obj pb).base = pb at hbase
    change ({ base := pb, fiber := pf } : U.{1, 4}.ext (circleTy (Γ := Γ))) = (secBase (Γ := Γ)).obj pb
    generalize hq : (secBase (Γ := Γ)).obj pb = q
    rw [hq] at hbase
    cases q with
    | mk qb qf =>
      change qb = pb at hbase
      subst hbase
      congr 1
      have haux : ∀ {X : Grpd.{1, 1}} (hX : X = Bℤ) (a b : X), a = b := by
        rintro _ rfl ⟨⟨⟩⟩ ⟨⟨⟩⟩; rfl
      exact haux (circleTy_obj_eq qb) pf qf

/-- Factorization of any morphism `f : p ⟶ q` in `U.{1, 4}.ext circleTy` through `loopPowMor` and
`secBase.map f.base`. -/
lemma extCircle_factor {Γ : Ctx.{4}} {p q : U.{1, 4}.ext (circleTy (Γ := Γ))} (f : p ⟶ q) :
    f = eqToHom (extCircle_obj_eq_secBase p) ≫
      loopPowMor ((secBase (Γ := Γ)).obj p.base) (extCircleInt f) ≫
      (secBase (Γ := Γ)).map f.base ≫
      eqToHom (extCircle_obj_eq_secBase q).symm := by
  apply extCircle_hom_ext
  · have hdisp := UnstructuredUniverse.sec_disp U.{1, 4} (circleTy (Γ := Γ)) circleBase circleBase_tp
    have hgm := Functor.congr_hom hdisp f.base
    have hbase_eq : ∀ {a b : U.{1, 4}.ext (circleTy (Γ := Γ))} (h : a = b),
        (eqToHom h).base = eqToHom (congrArg Functor.Groupoidal.base h) := by
      rintro _ _ rfl; rfl
    change f.base = (eqToHom (extCircle_obj_eq_secBase p)).base ≫
      𝟙 ((secBase (Γ := Γ)).obj p.base).base ≫
      ((secBase (Γ := Γ)).map f.base).base ≫
      (eqToHom (extCircle_obj_eq_secBase q).symm).base
    rw [hbase_eq, hbase_eq, Category.id_comp]
    have haux : ∀ {x' y' : Γ} (hx : x' = p.base) (hy : y' = q.base) (g' : x' ⟶ y')
        (hg' : g' = eqToHom hx ≫ f.base ≫ eqToHom hy.symm),
        f.base = eqToHom hx.symm ≫ g' ≫ eqToHom hy := by
      rintro _ _ rfl rfl _ rfl; simp
    exact haux (Functor.congr_obj hdisp p.base) (Functor.congr_obj hdisp q.base) _ hgm
  · rw [extCircleInt_comp, extCircleInt_comp, extCircleInt_comp, extCircleInt_loopPowMor,
      extCircleInt_secBase_map]
    have heq0 : ∀ {a b : U.{1, 4}.ext (circleTy (Γ := Γ))} (h : a = b),
        extCircleInt (eqToHom h) = 0 := by
      rintro _ _ rfl; exact extCircleInt_id _
    rw [heq0, heq0]
    omega

/-! ## Dependent circle induction `circleInd₁` via the total groupoid `U.{1, 4}.ext P` -/

section CircleInd

lemma circleInd_hb' {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} (hb : b ≫ U.{1, 4}.tp = secBase ≫ P) :
    toCoreAsSmallEquiv b ⋙ PGrpd.forgetToGrpd.{1, 1} =
      secBase ⋙ toCoreAsSmallEquiv P :=
  (UId.pt_tp b hb).trans (toCoreAsSmallEquiv_apply_comp_left secBase P)

/-- The point `b_x` lifted to the total groupoid `U.{1, 4}.ext P` over `secBase.obj x`. -/
abbrev indTotObj {Γ : Ctx.{4}}
    (P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = secBase ≫ P) (x : Γ) :
    U.{1, 4}.ext P :=
  (U.{1, 4}.substCons secBase P b hb).obj x

/-- The total-groupoid morphism `b(g) : indTotObj x ⟶ indTotObj y` covering `secBase.map g`. -/
abbrev indTotMap {Γ : Ctx.{4}}
    (P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = secBase ≫ P) {x y : Γ} (g : x ⟶ y) :
    indTotObj P b hb x ⟶ indTotObj P b hb y :=
  (U.{1, 4}.substCons secBase P b hb).map g

/-- A dependent loop step is an endomorphism `S x : indTotObj x ⟶ indTotObj x` in the total
groupoid `U.{1, 4}.ext P` whose base projection is `loopMor (secBase.obj x)` (up to `eqToHom`),
and which commutes with `indTotMap g` for every `g : x ⟶ y`. -/
structure CircleIndData {Γ : Ctx.{4}}
    (P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = secBase ≫ P) where
  step : ∀ x : Γ, indTotObj P b hb x ⟶ indTotObj P b hb x
  step_base : ∀ x : Γ,
    (U.{1, 4}.disp P).map (step x) =
      eqToHom (Functor.congr_obj (UnstructuredUniverse.substCons_disp U.{1, 4} secBase P b hb) x) ≫
      loopMor (secBase.obj x) ≫
      eqToHom (Functor.congr_obj (UnstructuredUniverse.substCons_disp U.{1, 4} secBase P b hb) x).symm
  step_natural : ∀ {x y : Γ} (g : x ⟶ y),
    step x ≫ indTotMap P b hb g = indTotMap P b hb g ≫ step y

/-- Lift `U.{1, 4}.ext circleTy` to `U.{1, 4}.ext P` using `zpowHom` in the groupoid `U.{1, 4}.ext P`! -/
def circleIndLift {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} {hb : b ≫ U.{1, 4}.tp = secBase ≫ P}
    (D : CircleIndData P b hb) :
    U.{1, 4}.ext (circleTy (Γ := Γ)) ⥤ U.{1, 4}.ext P where
  obj p := indTotObj P b hb p.base
  map {p q} f := zpowHom (D.step p.base) (extCircleInt f) ≫ indTotMap P b hb f.base
  map_id p := by
    rw [extCircleInt_id, zpowHom_zero, Category.id_comp]
    exact (U.{1, 4}.substCons secBase P b hb).map_id p.base
  map_comp {p q r} f g := by
    rw [extCircleInt_comp, zpowHom_add, Category.assoc]
    have hconj := zpowHom_conj (indTotMap P b hb f.base) (D.step p.base) (D.step q.base)
      (D.step_natural f.base) (extCircleInt g)
    have hmap : indTotMap P b hb (f.base ≫ g.base) =
        indTotMap P b hb f.base ≫ indTotMap P b hb g.base :=
      (U.{1, 4}.substCons secBase P b hb).map_comp f.base g.base
    change zpowHom (D.step p.base) (extCircleInt f) ≫
      zpowHom (D.step p.base) (extCircleInt g) ≫ indTotMap P b hb (f.base ≫ g.base) = _
    rw [hmap, ← Category.assoc (zpowHom (D.step p.base) (extCircleInt g)), hconj]
    simp only [Category.assoc]

lemma circleIndLift_comp_disp {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} {hb : b ≫ U.{1, 4}.tp = secBase ≫ P}
    (D : CircleIndData P b hb) :
    circleIndLift D ≫ U.{1, 4}.disp P = 𝟙 (U.{1, 4}.ext (circleTy (Γ := Γ))) := by
  have hsd := UnstructuredUniverse.substCons_disp U.{1, 4} secBase P b hb
  refine CategoryTheory.Functor.ext (fun p =>
    (Functor.congr_obj hsd p.base).trans (extCircle_obj_eq_secBase p).symm) (fun p q f => ?_)
  change (U.{1, 4}.disp P).map (zpowHom (D.step p.base) (extCircleInt f) ≫ indTotMap P b hb f.base) =
    eqToHom (by
      have h1 := Functor.congr_obj hsd p.base
      exact h1.trans (extCircle_obj_eq_secBase p).symm) ≫
    f ≫
    eqToHom (by
      have h2 := Functor.congr_obj hsd q.base
      exact (extCircle_obj_eq_secBase q).trans h2.symm)
  rw [CategoryTheory.Functor.map_comp, map_zpowHom (U.{1, 4}.disp P), D.step_base]
  have hpow : ∀ (k : Int),
      zpowHom (eqToHom (Functor.congr_obj hsd p.base) ≫ loopMor (secBase.obj p.base) ≫
        eqToHom (Functor.congr_obj hsd p.base).symm) k =
      eqToHom (Functor.congr_obj hsd p.base) ≫ loopPowMor (secBase.obj p.base) k ≫
        eqToHom (Functor.congr_obj hsd p.base).symm := by
    intro k
    have hconj := zpowHom_conj (eqToHom (Functor.congr_obj hsd p.base))
      (eqToHom (Functor.congr_obj hsd p.base) ≫ loopMor (secBase.obj p.base) ≫
        eqToHom (Functor.congr_obj hsd p.base).symm)
      (loopMor (secBase.obj p.base)) (by simp) k
    have hlp : zpowHom (loopMor (secBase.obj p.base)) k = loopPowMor (secBase.obj p.base) k := by
      clear hconj
      induction k using Int.induction_on with
      | zero => exact (loopPowMor_zero _).symm
      | succ n ih =>
        rw [zpowHom_add, ih, zpowHom_one, show loopMor _ = loopPowMor _ 1 from rfl, ← loopPowMor_add]
      | pred n ih =>
        have h1 : (-(n : Int) - 1) = -(n : Int) + (-1) := by omega
        have hinv : zpowHom (loopMor (secBase.obj p.base)) (-1) ≫ loopMor (secBase.obj p.base) = 𝟙 _ := by
          conv_lhs => rhs; rw [← zpowHom_one (loopMor (secBase.obj p.base))]
          rw [← zpowHom_add, Int.add_left_neg, zpowHom_zero]
        have hinv2 : loopPowMor (secBase.obj p.base) (-1) ≫ loopMor (secBase.obj p.base) = 𝟙 _ := by
          rw [show loopMor _ = loopPowMor _ 1 from rfl, ← loopPowMor_add, Int.add_left_neg, loopPowMor_zero]
        have hneg1 : zpowHom (loopMor (secBase.obj p.base)) (-1) = loopPowMor (secBase.obj p.base) (-1) :=
          (cancel_mono (loopMor (secBase.obj p.base))).mp (hinv.trans hinv2.symm)
        rw [h1, zpowHom_add, ih, hneg1, ← loopPowMor_add]
    rw [hlp] at hconj
    have h2 := congrArg (· ≫ eqToHom (Functor.congr_obj hsd p.base).symm) hconj
    simpa [Category.assoc] using h2
  have hgm : (U.{1, 4}.disp P).map (indTotMap P b hb f.base) =
      eqToHom (Functor.congr_obj hsd p.base) ≫
      (secBase (Γ := Γ)).map f.base ≫
      eqToHom (Functor.congr_obj hsd q.base).symm :=
    Functor.congr_hom hsd f.base
  rw [hpow, hgm]
  have hfac := extCircle_factor f
  have h3 := congrArg (fun m => eqToHom (Functor.congr_obj hsd p.base) ≫
    eqToHom (extCircle_obj_eq_secBase p).symm ≫ m ≫ eqToHom (extCircle_obj_eq_secBase q) ≫
    eqToHom (Functor.congr_obj hsd q.base).symm) hfac
  simpa [Category.assoc, eqToHom_trans_assoc] using h3.symm

/-- Dependent induction section `circleIndSection : U.{1, 4}.ext circleTy ⟶ U.{1, 4}.Tm`. -/
def circleIndSection {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} {hb : b ≫ U.{1, 4}.tp = secBase ≫ P}
    (D : CircleIndData P b hb) :
    U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Tm :=
  circleIndLift D ≫ U.{1, 4}.var P

lemma circleIndSection_tp {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} {hb : b ≫ U.{1, 4}.tp = secBase ≫ P}
    (D : CircleIndData P b hb) :
    circleIndSection D ≫ U.{1, 4}.tp = P := by
  dsimp only [circleIndSection]
  rw [Category.assoc, UnstructuredUniverse.var_tp, ← Category.assoc,
    circleIndLift_comp_disp, Category.id_comp]

/-- Strict computation on `circleBase`: `secBase ≫ circleIndSection D = b`! -/
lemma sec_base_comp_circleIndSection {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} {hb : b ≫ U.{1, 4}.tp = secBase ≫ P}
    (D : CircleIndData P b hb) :
    secBase ≫ circleIndSection D = b := by
  dsimp only [circleIndSection]
  rw [← Category.assoc]
  have hlift : secBase ≫ circleIndLift D = U.{1, 4}.substCons secBase P b hb := by
    have hdisp := UnstructuredUniverse.sec_disp U.{1, 4} (circleTy (Γ := Γ)) circleBase circleBase_tp
    refine CategoryTheory.Functor.ext (fun x =>
      congrArg (indTotObj P b hb) (Functor.congr_obj hdisp x)) (fun x y g => ?_)
    change zpowHom (D.step (secBase.obj x).base) (extCircleInt (secBase.map g)) ≫
      indTotMap P b hb (secBase.map g).base =
      eqToHom _ ≫ indTotMap P b hb g ≫ eqToHom _
    rw [extCircleInt_secBase_map, zpowHom_zero, Category.id_comp]
    have hgm := Functor.congr_hom hdisp g
    have haux : ∀ {x' y' : Γ} (hx : x' = x) (hy : y' = y) (g' : x' ⟶ y')
        (hg' : g' = eqToHom hx ≫ g ≫ eqToHom hy.symm),
        indTotMap P b hb g' =
          eqToHom (congrArg (indTotObj P b hb) hx) ≫
          indTotMap P b hb g ≫
          eqToHom (congrArg (indTotObj P b hb) hy).symm := by
      rintro _ _ rfl rfl _ rfl; simp
    exact haux (Functor.congr_obj hdisp x) (Functor.congr_obj hdisp y) _ hgm
  rw [hlift, UnstructuredUniverse.substCons_var]

/-- Dependent induction `circleIndTm : Γ ⟶ U.{1, 4}.Tm` of type `Pi P`. -/
def circleIndTm {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} {hb : b ≫ U.{1, 4}.tp = secBase ≫ P}
    (D : CircleIndData P b hb) : Γ ⟶ U.{1, 4}.Tm :=
  UMonomorphicPi.{1, 4}.lam P (circleIndSection D) (circleIndSection_tp D)

lemma circleIndTm_tp {Γ : Ctx.{4}}
    {P : U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} {hb : b ≫ U.{1, 4}.tp = secBase ≫ P}
    (D : CircleIndData P b hb) :
    circleIndTm D ≫ U.{1, 4}.tp = UMonomorphicPi.{1, 4}.Pi P :=
  UMonomorphicPi.{1, 4}.lam_tp ..

end CircleInd

end GroupoidModel.Circle
