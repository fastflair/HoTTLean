module

public import HoTTLean.Groupoids.UHom
public import HoTTLean.Groupoids.Funext

/-!
# The Circle `S¹` (`Bℤ`) and Level-1 Eliminators in `GroupoidModel`

Constructs the 1-truncated circle `Bℤ : Grpd.{1, 1}` (the delooping groupoid of `ℤ`, with one
object `PUnit.unit` and automorphism group `ℤ`), together with:
* `circleTy`, `circleBase`, `circleLoop` in `U.{1, 4}`
* `circleRec₁` (non-dependent recursion into any family `A : Γ ⟶ U.{1, 4}.Ty`), with strict
  computation on `circleBase` (`sec_base_comp_circleRecSection`)

Because `GroupoidModel.uHomSeq` and `GroupoidModel.SetModel.uHomSeq` share the exact same
universes `U.{1, 4}` and `U.{2, 4}` at levels 1 and 2, all of these constructions interpret
`S¹` simultaneously in both models.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Functor.Groupoidal GroupoidModel

namespace GroupoidModel.Circle

/-! ## The delooping groupoid `Bℤ : Grpd.{1, 1}` -/

/-- Carrier of the single-object delooping groupoid `Bℤ`. -/
structure BZObj : Type 1 where
  unit : PUnit.{2}

instance : Groupoid.{1} BZObj where
  Hom _ _ := ULift.{1} Int
  id _ := ⟨0⟩
  comp f g := ⟨f.down + g.down⟩
  inv f := ⟨-f.down⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Int.add_assoc]
  inv_comp f := by cases f; simp
  comp_inv f := by cases f; simp

/-- The circle groupoid `Bℤ` in `Grpd.{1, 1}`. -/
def Bℤ : Grpd.{1, 1} := Grpd.of BZObj

/-- The unique object of `Bℤ`. -/
def bzPt : Bℤ := ⟨PUnit.unit⟩

/-- The generating loop `1 : ℤ` in `Bℤ`. -/
def bzLoop : bzPt ⟶ bzPt := ULift.up (1 : Int)

lemma bzObj_eq (x : Bℤ) : x = bzPt := by
  cases x with | mk u => cases u; rfl

/-- Transport the generating loop `1 : ℤ` into any groupoid `X = Bℤ`. -/
def bzLoopIn {X : Grpd.{1, 1}} (hX : X = Bℤ) (a : X) : a ⟶ a := by
  subst hX; exact ULift.up (1 : Int)

/-- Extract the integer `k : ℤ` from any morphism `f : F.obj a ⟶ b` over `X = Bℤ`, `Y = Bℤ`. -/
def bzHomInt {X Y : Grpd.{1, 1}} (hX : X = Bℤ) (hY : Y = Bℤ)
    (F : X ⥤ Y) (hF : F = eqToHom (hX.trans hY.symm))
    {a : X} {b : Y} (f : F.obj a ⟶ b) : Int := by
  subst hX; subst hY; subst hF; exact f.down

/-! ## Integer powers of endomorphisms in a groupoid -/

section ZPow

variable {C : Type*} [Groupoid C]

/-- Natural-number power `m ^ n : a ⟶ a` of an endomorphism in a groupoid. -/
def npowHom {a : C} (m : a ⟶ a) : Nat → (a ⟶ a)
  | 0 => 𝟙 a
  | n + 1 => npowHom m n ≫ m

/-- Integer power `m ^ k : a ⟶ a` of an endomorphism in a groupoid. -/
def zpowHom {a : C} (m : a ⟶ a) : Int → (a ⟶ a)
  | Int.ofNat n => npowHom m n
  | Int.negSucc n => npowHom (inv m) (n + 1)

@[simp] lemma zpowHom_zero {a : C} (m : a ⟶ a) : zpowHom m 0 = 𝟙 a := rfl

@[simp] lemma zpowHom_one {a : C} (m : a ⟶ a) : zpowHom m 1 = m := by
  change 𝟙 a ≫ m = m
  exact Category.id_comp m

@[simp] lemma zpowHom_neg_one {a : C} (m : a ⟶ a) : zpowHom m (-1) = inv m := by
  change 𝟙 a ≫ inv m = inv m
  exact Category.id_comp (inv m)

lemma zpowHom_add_one {a : C} (m : a ⟶ a) (k : Int) :
    zpowHom m (k + 1) = zpowHom m k ≫ m := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change 𝟙 a = (𝟙 a ≫ inv m) ≫ m
      rw [Category.id_comp, IsIso.inv_hom_id]
    | succ n =>
      change npowHom (inv m) (n + 1) = (npowHom (inv m) (n + 1) ≫ inv m) ≫ m
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma zpowHom_sub_one {a : C} (m : a ⟶ a) (k : Int) :
    zpowHom m (k - 1) = zpowHom m k ≫ inv m := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change 𝟙 a ≫ inv m = 𝟙 a ≫ inv m
      rfl
    | succ n =>
      have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
        change (n + 1 : Int) - 1 = (n : Int); omega
      rw [hsub]
      change npowHom m n = (npowHom m n ≫ m) ≫ inv m
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  | negSucc n => rfl

lemma zpowHom_add {a : C} (m : a ⟶ a) (j k : Int) :
    zpowHom m (j + k) = zpowHom m j ≫ zpowHom m k := by
  cases k with
  | ofNat n =>
    induction n with
    | zero =>
      change zpowHom m (j + 0) = zpowHom m j ≫ 𝟙 a
      rw [Int.add_zero, Category.comp_id]
    | succ n ih =>
      have h : j + Int.ofNat (n + 1) = (j + Int.ofNat n) + 1 := by
        change j + (n + 1 : Int) = (j + (n : Int)) + 1; omega
      rw [h, zpowHom_add_one, ih]
      exact Category.assoc ..
  | negSucc n =>
    induction n with
    | zero =>
      have h : j + Int.negSucc 0 = j - 1 := by omega
      rw [h, zpowHom_sub_one, show Int.negSucc 0 = (-1 : Int) from rfl, zpowHom_neg_one]
    | succ n ih =>
      have h : j + Int.negSucc (n + 1) = (j + Int.negSucc n) - 1 := by omega
      rw [h, zpowHom_sub_one, ih]
      exact Category.assoc ..

lemma npowHom_conj {a b : C} (e : a ⟶ b) (m : a ⟶ a) (m' : b ⟶ b)
    (h : m ≫ e = e ≫ m') (n : Nat) :
    npowHom m n ≫ e = e ≫ npowHom m' n := by
  induction n with
  | zero => simp [npowHom]
  | succ n ih =>
    simp only [npowHom, Category.assoc]
    rw [h, ← Category.assoc, ih, Category.assoc]

lemma zpowHom_conj {a b : C} (e : a ⟶ b) (m : a ⟶ a) (m' : b ⟶ b)
    (h : m ≫ e = e ≫ m') (k : Int) :
    zpowHom m k ≫ e = e ≫ zpowHom m' k := by
  have hinv : inv m ≫ e = e ≫ inv m' := by
    rw [← Category.id_comp (e ≫ inv m'), ← IsIso.inv_hom_id m, Category.assoc,
      ← Category.assoc m e, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  cases k with
  | ofNat n => exact npowHom_conj e m m' h n
  | negSucc n => exact npowHom_conj e (inv m) (inv m') hinv (n + 1)

lemma map_npowHom {D : Type*} [Groupoid D] (F : C ⥤ D) {a : C} (m : a ⟶ a) (n : Nat) :
    F.map (npowHom m n) = npowHom (F.map m) n := by
  induction n with
  | zero => exact F.map_id a
  | succ n ih => rw [npowHom, npowHom, F.map_comp, ih]

lemma map_zpowHom {D : Type*} [Groupoid D] (F : C ⥤ D) {a : C} (m : a ⟶ a) (k : Int) :
    F.map (zpowHom m k) = zpowHom (F.map m) k := by
  cases k with
  | ofNat n => exact map_npowHom F m n
  | negSucc n =>
    change F.map (npowHom (inv m) (n + 1)) = npowHom (inv (F.map m)) (n + 1)
    rw [map_npowHom, F.map_inv]

end ZPow

/-! ## `circleTy`, `circleBase`, and `circleLoop` in `U.{1, 4}` -/

def circleTy {Γ : Ctx.{4}} : Γ ⟶ U.{1, 4}.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj Bℤ)

lemma comp_circleTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ circleTy (Γ := Γ) = circleTy (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (circleTy (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

def circleBase {Γ : Ctx.{4}} : Γ ⟶ U.{1, 4}.Tm :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj ⟨Bℤ, bzPt⟩)

lemma circleBase_tp {Γ : Ctx.{4}} :
    circleBase (Γ := Γ) ≫ U.{1, 4}.tp = circleTy (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv circleBase ⋙ PGrpd.forgetToGrpd.{1, 1} = toCoreAsSmallEquiv circleTy
  rw [circleBase, circleTy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma comp_circleBase {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ circleBase (Γ := Γ) = circleBase (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (circleBase (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma circleBase_pt_tp {Γ : Ctx.{4}} :
    toCoreAsSmallEquiv (circleBase (Γ := Γ)) ⋙ PGrpd.forgetToGrpd.{1, 1} =
      toCoreAsSmallEquiv (circleTy (Γ := Γ)) :=
  UId.pt_tp circleBase circleBase_tp

lemma circleTy_obj_eq {Γ : Ctx.{4}} (x : Γ) :
    (toCoreAsSmallEquiv (circleTy (Γ := Γ))).obj x = Bℤ :=
  Functor.congr_obj (Equiv.apply_symm_apply _ _) x

lemma circleTy_map_eq {Γ : Ctx.{4}} {x y : Γ} (f : x ⟶ y) :
    (toCoreAsSmallEquiv (circleTy (Γ := Γ))).map f =
      eqToHom ((circleTy_obj_eq x).trans (circleTy_obj_eq y).symm) := by
  have h : toCoreAsSmallEquiv (circleTy (Γ := Γ)) = (Functor.const ↑Γ).obj Bℤ :=
    Equiv.apply_symm_apply _ _
  have hm := Functor.congr_hom h f
  refine hm.trans ?_
  change eqToHom (circleTy_obj_eq x) ≫ 𝟙 Bℤ ≫ eqToHom (circleTy_obj_eq y).symm = _
  rw [Category.id_comp, eqToHom_trans]

def circleLoopFunctor {Γ : Ctx.{4}} : Γ ⥤ PGrpd.{1, 1} where
  obj x :=
    ⟨FunctorOperation.IdObj (circleBase_pt_tp (Γ := Γ)) (circleBase_pt_tp (Γ := Γ)) x,
     Discrete.mk (bzLoopIn (circleTy_obj_eq x) (PGrpd.objFiber' (circleBase_pt_tp (Γ := Γ)) x))⟩
  map {x y} f :=
    ⟨FunctorOperation.IdMap (circleBase_pt_tp (Γ := Γ)) (circleBase_pt_tp (Γ := Γ)) f,
     ⟨by
       have h1 : ∀ {X Y : Grpd.{1, 1}} (hX : X = Bℤ) (hY : Y = Bℤ)
           (a : X) (b : Y) (F : X ⥤ Y) (hF : F = eqToHom (hX.trans hY.symm))
           (p : F.obj a ⟶ b),
           inv p ≫ F.map (bzLoopIn hX a) ≫ p = bzLoopIn hY b := by
         rintro _ _ rfl rfl ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ rfl ⟨k⟩
         simp only [bzLoopIn, eqToHom_refl, Grpd.id_eq_id]
         let m : bzPt ⟶ bzPt := ⟨k⟩
         let u : bzPt ⟶ bzPt := ⟨1⟩
         have hcomm : u ≫ m = m ≫ u := by
           change ULift.up (1 + k) = ULift.up (k + 1); congr 1; omega
         change CategoryTheory.inv m ≫ u ≫ m = u
         rw [hcomm, IsIso.inv_hom_id_assoc]
       exact h1 (circleTy_obj_eq x) (circleTy_obj_eq y)
         (PGrpd.objFiber' (circleBase_pt_tp (Γ := Γ)) x)
         (PGrpd.objFiber' (circleBase_pt_tp (Γ := Γ)) y)
         ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map f)
         (circleTy_map_eq f)
         (PGrpd.mapFiber' (circleBase_pt_tp (Γ := Γ)) f)⟩⟩
  map_id x := by
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (a b : Discrete.Hom _ _) => by cases a; cases b; rfl) _ _
    · exact FunctorOperation.IdMap_id ..
  map_comp f g := by
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (a b : Discrete.Hom _ _) => by cases a; cases b; rfl) _ _
    · exact FunctorOperation.IdMap_comp ..

def circleLoop {Γ : Ctx.{4}} : Γ ⟶ U.{1, 4}.Tm :=
  toCoreAsSmallEquiv.symm (circleLoopFunctor (Γ := Γ))

lemma circleLoop_tp {Γ : Ctx.{4}} :
    circleLoop (Γ := Γ) ≫ U.{1, 4}.tp =
      UId.Id circleBase circleBase circleBase_tp circleBase_tp := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv circleLoop ⋙ PGrpd.forgetToGrpd.{1, 1} =
    toCoreAsSmallEquiv (UId.Id circleBase circleBase circleBase_tp circleBase_tp)
  dsimp only [circleLoop, UId.Id]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma comp_circleLoop {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ circleLoop (Γ := Γ) = circleLoop (Γ := Δ) := by
  apply toCoreAsSmallEquiv.injective
  refine (toCoreAsSmallEquiv_apply_comp_left σ circleLoop).trans ?_
  refine (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply _ _)).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  have hbase : (σ ⋙ circleLoopFunctor (Γ := Γ)) ⋙ PGrpd.forgetToGrpd.{1, 1} =
      circleLoopFunctor (Γ := Δ) ⋙ PGrpd.forgetToGrpd.{1, 1} := by
    change σ ⋙ FunctorOperation.Id (circleBase_pt_tp (Γ := Γ)) (circleBase_pt_tp (Γ := Γ)) =
      FunctorOperation.Id (circleBase_pt_tp (Γ := Δ)) (circleBase_pt_tp (Γ := Δ))
    have h1 := FunctorOperation.Id_comp σ (circleBase_pt_tp (Γ := Γ)) (circleBase_pt_tp (Γ := Γ))
    have h2 : σ ⋙ toCoreAsSmallEquiv (circleBase (Γ := Γ)) =
        toCoreAsSmallEquiv (circleBase (Γ := Δ)) :=
      (toCoreAsSmallEquiv_apply_comp_left σ circleBase).symm.trans
        (congrArg toCoreAsSmallEquiv (comp_circleBase σ))
    have h3 : σ ⋙ toCoreAsSmallEquiv (circleTy (Γ := Γ)) =
        toCoreAsSmallEquiv (circleTy (Γ := Δ)) :=
      (toCoreAsSmallEquiv_apply_comp_left σ circleTy).symm.trans
        (congrArg toCoreAsSmallEquiv (comp_circleTy σ))
    have haux : ∀ (A₁ A₂ : Δ ⥤ Grpd.{1, 1}) (hA : A₁ = A₂)
        (b₁ b₂ : Δ ⥤ PGrpd.{1, 1}) (hb : b₁ = b₂)
        (p₁ : b₁ ⋙ PGrpd.forgetToGrpd = A₁) (p₂ : b₂ ⋙ PGrpd.forgetToGrpd = A₂),
        FunctorOperation.Id p₁ p₁ = FunctorOperation.Id p₂ p₂ := by
      rintro _ _ rfl _ _ rfl _ _; rfl
    exact h1.symm.trans (haux _ _ h3 _ _ h2 _ _)
  apply PGrpd.Functor.hext
  · exact hbase
  · intro x
    dsimp [circleLoopFunctor]
    have haux : ∀ {X Y : Grpd.{1, 1}} (hX : X = Bℤ) (hY : Y = Bℤ)
        (a : X) (b : Y) (hab : HEq a b),
        HEq (Discrete.mk (bzLoopIn hX a) : Discrete (a ⟶ a))
            (Discrete.mk (bzLoopIn hY b) : Discrete (b ⟶ b)) := by
      rintro _ _ rfl rfl ⟨⟨⟩⟩ ⟨⟨⟩⟩ _; exact HEq.rfl
    have hab : HEq (PGrpd.objFiber' (circleBase_pt_tp (Γ := Γ)) (σ.obj x))
        (PGrpd.objFiber' (circleBase_pt_tp (Γ := Δ)) x) := by
      have h1 : (toCoreAsSmallEquiv (circleBase (Γ := Γ))).obj (σ.obj x) =
          (toCoreAsSmallEquiv (circleBase (Γ := Δ))).obj x :=
        Functor.congr_obj ((toCoreAsSmallEquiv_apply_comp_left σ circleBase).symm.trans
          (congrArg toCoreAsSmallEquiv (comp_circleBase σ))) x
      have hf1 : HEq ((toCoreAsSmallEquiv (circleBase (Γ := Γ))).obj (σ.obj x)).fiber
          ((toCoreAsSmallEquiv (circleBase (Γ := Δ))).obj x).fiber := by
        cases h1; exact HEq.rfl
      exact (PGrpd.objFiber'_heq (circleBase_pt_tp (Γ := Γ))).trans <|
        hf1.trans (PGrpd.objFiber'_heq (circleBase_pt_tp (Γ := Δ))).symm
    exact haux (circleTy_obj_eq (σ.obj x)) (circleTy_obj_eq x) _ _ hab
  · intro x y f
    have hobj : ∀ z : Δ, HEq ((σ ⋙ circleLoopFunctor (Γ := Γ)).obj z).fiber
        ((circleLoopFunctor (Γ := Δ)).obj z).fiber := by
      intro z
      dsimp [circleLoopFunctor]
      have haux : ∀ {X Y : Grpd.{1, 1}} (hX : X = Bℤ) (hY : Y = Bℤ)
          (a : X) (b : Y) (hab : HEq a b),
          HEq (Discrete.mk (bzLoopIn hX a) : Discrete (a ⟶ a))
              (Discrete.mk (bzLoopIn hY b) : Discrete (b ⟶ b)) := by
        rintro _ _ rfl rfl ⟨⟨⟩⟩ ⟨⟨⟩⟩ _; exact HEq.rfl
      have hab : HEq (PGrpd.objFiber' (circleBase_pt_tp (Γ := Γ)) (σ.obj z))
          (PGrpd.objFiber' (circleBase_pt_tp (Γ := Δ)) z) := by
        have h1 : (toCoreAsSmallEquiv (circleBase (Γ := Γ))).obj (σ.obj z) =
            (toCoreAsSmallEquiv (circleBase (Γ := Δ))).obj z :=
          Functor.congr_obj ((toCoreAsSmallEquiv_apply_comp_left σ circleBase).symm.trans
            (congrArg toCoreAsSmallEquiv (comp_circleBase σ))) z
        have hf1 : HEq ((toCoreAsSmallEquiv (circleBase (Γ := Γ))).obj (σ.obj z)).fiber
            ((toCoreAsSmallEquiv (circleBase (Γ := Δ))).obj z).fiber := by
          cases h1; exact HEq.rfl
        exact (PGrpd.objFiber'_heq (circleBase_pt_tp (Γ := Γ))).trans <|
          hf1.trans (PGrpd.objFiber'_heq (circleBase_pt_tp (Γ := Δ))).symm
      exact haux (circleTy_obj_eq (σ.obj z)) (circleTy_obj_eq z) _ _ hab
    have haux_hom : ∀ {X₁ X₂ Y₁ Y₂ : Grpd.{1, 1}}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂)
        (a₁ : X₁) (a₂ : X₂) (b₁ : Y₁) (b₂ : Y₂)
        (ha : HEq a₁ a₂) (hb : HEq b₁ b₂)
        (F₁ : X₁ ⟶ Y₁) (F₂ : X₂ ⟶ Y₂)
        (hF : F₁ = eqToHom hX ≫ F₂ ≫ eqToHom hY.symm)
        (α : Type 1) (hY₁ : Y₁ = Grpd.of (Discrete α))
        (m₁ : F₁.obj a₁ ⟶ b₁) (m₂ : F₂.obj a₂ ⟶ b₂),
        HEq m₁ m₂ := by
      rintro _ _ _ _ rfl rfl a _ b _ rfl rfl F₁ F₂ hF α rfl m₁ m₂
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hF
      subst hF
      exact heq_of_eq ((fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) m₁ m₂)
    exact haux_hom (Functor.congr_obj hbase x) (Functor.congr_obj hbase y)
      _ _ _ _ (hobj x) (hobj y) _ _ (Functor.congr_hom hbase f) _ rfl _ _

/-! ## Non-dependent recursion `circleRec₁` on `Bℤ` -/

section CircleRec

lemma circleRec_hl' {Γ : Ctx.{4}}
    {A : Γ ⟶ U.{1, 4}.Ty}
    {b : Γ ⟶ U.{1, 4}.Tm} (hb : b ≫ U.{1, 4}.tp = A)
    {l : Γ ⟶ U.{1, 4}.Tm} (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) :
    toCoreAsSmallEquiv l ⋙ PGrpd.forgetToGrpd.{1, 1} =
      FunctorOperation.Id (UId.pt_tp b hb) (UId.pt_tp b hb) := by
  simpa [UId.Id] using UId.pt_tp l hl

/-- The endomorphism `l_x : b_x ⟶ b_x` in `(toCoreAsSmallEquiv A).obj x` extracted from `l`. -/
def loopEndo {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) (x : Γ) :
    PGrpd.objFiber' (UId.pt_tp b hb) x ⟶ PGrpd.objFiber' (UId.pt_tp b hb) x :=
  (PGrpd.objFiber' (circleRec_hl' hb hl) x).as

lemma loopEndo_natural {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb)
    {x y : Γ} (g : x ⟶ y) :
    ((toCoreAsSmallEquiv A).map g).map (loopEndo A b hb l hl x) ≫
      PGrpd.mapFiber' (UId.pt_tp b hb) g =
    PGrpd.mapFiber' (UId.pt_tp b hb) g ≫ loopEndo A b hb l hl y := by
  have hfib := PGrpd.mapFiber' (circleRec_hl' hb hl) g
  have heq : inv (PGrpd.mapFiber' (UId.pt_tp b hb) g) ≫
      ((toCoreAsSmallEquiv A).map g).map (loopEndo A b hb l hl x) ≫
      PGrpd.mapFiber' (UId.pt_tp b hb) g = loopEndo A b hb l hl y :=
    Discrete.eq_of_hom hfib
  rw [← heq, IsIso.hom_inv_id_assoc]

/-- Extract the integer `k : ℤ` from any morphism `f : p ⟶ q` in `U.{1, 4}.ext circleTy`. -/
def extCircleInt {Γ : Ctx.{4}} {p q : U.{1, 4}.ext (circleTy (Γ := Γ))} (f : p ⟶ q) : Int :=
  bzHomInt (circleTy_obj_eq p.base) (circleTy_obj_eq q.base)
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map f.base) (circleTy_map_eq f.base) f.fiber

lemma extCircleInt_id {Γ : Ctx.{4}} (p : U.{1, 4}.ext (circleTy (Γ := Γ))) :
    extCircleInt (𝟙 p) = 0 := by
  have haux : ∀ {X : Grpd.{1, 1}} (hX : X = Bℤ) (a : X)
      (F : X ⥤ X) (hF : F = eqToHom (hX.trans hX.symm))
      (hFid : F = 𝟭 X) (f : F.obj a ⟶ a) (hf : f = eqToHom (by rw [hFid]; rfl)),
      bzHomInt hX hX F hF f = 0 := by
    rintro _ rfl ⟨⟨⟩⟩ _ rfl _ _ rfl; rfl
  exact haux (circleTy_obj_eq p.base) p.fiber
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map (𝟙 p.base))
    (circleTy_map_eq (𝟙 p.base))
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map_id p.base)
    (Functor.Grothendieck.Hom.fiber (𝟙 p)) rfl

lemma extCircleInt_comp {Γ : Ctx.{4}} {p q r : U.{1, 4}.ext (circleTy (Γ := Γ))} (f : p ⟶ q) (g : q ⟶ r) :
    extCircleInt (f ≫ g) = extCircleInt f + extCircleInt g := by
  have haux : ∀ {X Y Z : Grpd.{1, 1}} (hX : X = Bℤ) (hY : Y = Bℤ) (hZ : Z = Bℤ)
      (a : X) (b : Y) (c : Z)
      (F : X ⥤ Y) (G : Y ⥤ Z) (FG : X ⥤ Z)
      (hF : F = eqToHom (hX.trans hY.symm))
      (hG : G = eqToHom (hY.trans hZ.symm))
      (hFG : FG = eqToHom (hX.trans hZ.symm))
      (hcomp : FG = F ⋙ G)
      (f₁ : F.obj a ⟶ b) (g₁ : G.obj b ⟶ c)
      (fg : FG.obj a ⟶ c)
      (hfg : fg = eqToHom (congrArg (fun H : X ⥤ Z => H.obj a) hcomp) ≫ G.map f₁ ≫ g₁),
      bzHomInt hX hZ FG hFG fg = bzHomInt hX hY F hF f₁ + bzHomInt hY hZ G hG g₁ := by
    rintro _ _ _ rfl rfl rfl ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ _ _ rfl rfl rfl _ ⟨k₁⟩ ⟨k₂⟩ _ rfl
    change (0 + (k₁ + k₂) : Int) = k₁ + k₂
    omega
  exact haux (circleTy_obj_eq p.base) (circleTy_obj_eq q.base) (circleTy_obj_eq r.base)
    p.fiber q.fiber r.fiber _ _ _
    (circleTy_map_eq f.base) (circleTy_map_eq g.base) (circleTy_map_eq (f.base ≫ g.base))
    ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map_comp f.base g.base)
    f.fiber g.fiber (f ≫ g).fiber rfl

set_option backward.isDefEq.respectTransparency false in
/-- The non-dependent recursion section `U.{1, 4}.ext circleTy ⥤ PGrpd.{1, 1}` over `disp circleTy ≫ A`. -/
def circleRecSectionFunctor {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) :
    U.{1, 4}.ext (circleTy (Γ := Γ)) ⥤ PGrpd.{1, 1} where
  obj p := ⟨(toCoreAsSmallEquiv A).obj p.base, PGrpd.objFiber' (UId.pt_tp b hb) p.base⟩
  map {p q} f :=
    ⟨(toCoreAsSmallEquiv A).map f.base,
     ((toCoreAsSmallEquiv A).map f.base).map (zpowHom (loopEndo A b hb l hl p.base) (extCircleInt f)) ≫
       PGrpd.mapFiber' (UId.pt_tp b hb) f.base⟩
  map_id p := by
    apply Functor.Grothendieck.Hom.ext
    · dsimp only
      rw [extCircleInt_id, zpowHom_zero, CategoryTheory.Functor.map_id]
      refine (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans ?_
      change eqToHom _ ≫ PGrpd.mapFiber' (UId.pt_tp b hb) (𝟙 p.base) = _
      rw [PGrpd.mapFiber'_id]
      simp
    · exact (toCoreAsSmallEquiv A).map_id p.base
  map_comp {p q r} f g := by
    apply Functor.Grothendieck.Hom.ext
    · dsimp only
      rw [extCircleInt_comp, zpowHom_add, CategoryTheory.Functor.map_comp, Category.assoc]
      change eqToHom _ ≫
        ((toCoreAsSmallEquiv A).map (f.base ≫ g.base)).map
          (zpowHom (loopEndo A b hb l hl p.base) (extCircleInt f)) ≫
        ((toCoreAsSmallEquiv A).map (f.base ≫ g.base)).map
          (zpowHom (loopEndo A b hb l hl p.base) (extCircleInt g)) ≫
        PGrpd.mapFiber' (UId.pt_tp b hb) (f.base ≫ g.base) =
        eqToHom _ ≫ ((toCoreAsSmallEquiv A).map g.base).map
          (((toCoreAsSmallEquiv A).map f.base).map
            (zpowHom (loopEndo A b hb l hl p.base) (extCircleInt f)) ≫
            PGrpd.mapFiber' (UId.pt_tp b hb) f.base) ≫
          ((toCoreAsSmallEquiv A).map g.base).map
            (zpowHom (loopEndo A b hb l hl q.base) (extCircleInt g)) ≫
          PGrpd.mapFiber' (UId.pt_tp b hb) g.base
      have hconj := zpowHom_conj (PGrpd.mapFiber' (UId.pt_tp b hb) f.base)
        (((toCoreAsSmallEquiv A).map f.base).map (loopEndo A b hb l hl p.base))
        (loopEndo A b hb l hl q.base)
        (loopEndo_natural A b hb l hl f.base)
        (extCircleInt g)
      rw [← map_zpowHom ((toCoreAsSmallEquiv A).map f.base)] at hconj
      have haux : ∀ {X Y : Grpd.{1, 1}} (F G : X ⥤ Y) (hFG : F = G) {u v w : X}
          (m₁ : u ⟶ v) (m₂ : v ⟶ w) {z : Y} (e₁ : F.obj w ⟶ z) (e₂ : G.obj w ⟶ z),
          e₁ = eqToHom (congrArg (fun H : X ⥤ Y => H.obj w) hFG) ≫ e₂ →
          eqToHom (congrArg (fun H : X ⥤ Y => H.obj u) hFG).symm ≫ F.map m₁ ≫ F.map m₂ ≫ e₁ =
          G.map m₁ ≫ G.map m₂ ≫ e₂ := by
        rintro _ _ F _ rfl _ _ _ m₁ m₂ _ _ e₂ rfl; simp
      have hcomp := PGrpd.mapFiber'_comp' (UId.pt_tp b hb) f.base g.base
      have hL := haux ((toCoreAsSmallEquiv A).map (f.base ≫ g.base))
        ((toCoreAsSmallEquiv A).map f.base ⋙ (toCoreAsSmallEquiv A).map g.base)
        ((toCoreAsSmallEquiv A).map_comp f.base g.base)
        (zpowHom (loopEndo A b hb l hl p.base) (extCircleInt f))
        (zpowHom (loopEndo A b hb l hl p.base) (extCircleInt g))
        (PGrpd.mapFiber' (UId.pt_tp b hb) (f.base ≫ g.base))
        (((toCoreAsSmallEquiv A).map g.base).map (PGrpd.mapFiber' (UId.pt_tp b hb) f.base) ≫
          PGrpd.mapFiber' (UId.pt_tp b hb) g.base)
        (by simp)
      refine hL.trans ?_
      simp only [Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_refl,
        Category.id_comp]
      rw [← Category.assoc _ (((toCoreAsSmallEquiv A).map g.base).map (PGrpd.mapFiber' (UId.pt_tp b hb) f.base)),
        ← CategoryTheory.Functor.map_comp, hconj, CategoryTheory.Functor.map_comp, Category.assoc]
    · exact (toCoreAsSmallEquiv A).map_comp f.base g.base

def circleRecSection {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) :
    U.{1, 4}.ext (circleTy (Γ := Γ)) ⟶ U.{1, 4}.Tm :=
  toCoreAsSmallEquiv.symm (circleRecSectionFunctor A b hb l hl)

lemma circleRecSection_tp {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) :
    circleRecSection A b hb l hl ≫ U.{1, 4}.tp = U.{1, 4}.disp circleTy ≫ A := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv (circleRecSection A b hb l hl) ⋙ PGrpd.forgetToGrpd.{1, 1} =
    U.{1, 4}.disp circleTy ⋙ toCoreAsSmallEquiv A
  dsimp only [circleRecSection]
  rw [Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Strict computation on `circleBase`: `sec circleTy circleBase ≫ circleRecSection = b`. -/
lemma sec_base_comp_circleRecSection {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) :
    U.{1, 4}.sec circleTy circleBase circleBase_tp ≫ circleRecSection A b hb l hl = b := by
  apply toCoreAsSmallEquiv.injective
  refine (toCoreAsSmallEquiv_apply_comp_left _ _).trans ?_
  dsimp only [circleRecSection]
  rw [Equiv.apply_symm_apply]
  apply PGrpd.Functor.hext
  · have hdisp := UnstructuredUniverse.sec_disp U.{1, 4} (circleTy (Γ := Γ)) circleBase circleBase_tp
    have h1 : (U.{1, 4}.sec circleTy circleBase circleBase_tp ⋙ circleRecSectionFunctor A b hb l hl) ⋙
        PGrpd.forgetToGrpd.{1, 1} = toCoreAsSmallEquiv A := by
      change (U.{1, 4}.sec circleTy circleBase circleBase_tp ⋙ U.{1, 4}.disp circleTy) ⋙
        toCoreAsSmallEquiv A = toCoreAsSmallEquiv A
      rw [show U.{1, 4}.sec circleTy circleBase circleBase_tp ⋙ U.{1, 4}.disp circleTy = 𝟙 Γ from hdisp]
      rfl
    exact h1.trans (UId.pt_tp b hb).symm
  · intro x
    dsimp [circleRecSectionFunctor]
    have hbase : ((U.{1, 4}.sec circleTy circleBase circleBase_tp).obj x).base = x := by
      rw [U.sec_eq]; rfl
    have haux : ∀ (y : Γ) (hy : y = x),
        HEq (PGrpd.objFiber' (UId.pt_tp b hb) y) ((toCoreAsSmallEquiv b).obj x).fiber := by
      rintro _ rfl
      exact PGrpd.objFiber'_heq (UId.pt_tp b hb)
    exact haux _ hbase
  · intro x y g
    have hint : extCircleInt ((U.{1, 4}.sec circleTy circleBase circleBase_tp).map g) = 0 := by
      have hvar := UnstructuredUniverse.sec_var U.{1, 4} (circleTy (Γ := Γ)) circleBase circleBase_tp
      have hvar_eq : toCoreAsSmallEquiv (U.{1, 4}.var (circleTy (Γ := Γ))) =
          Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ))) := by
        dsimp [U, GroupoidModel.U.var]; exact Equiv.apply_symm_apply _ _
      let secB : Γ ⟶ U.{1, 4}.ext (circleTy (Γ := Γ)) :=
        U.{1, 4}.sec circleTy circleBase circleBase_tp
      have hcomp_eq : (secB : Γ ⥤ _) ⋙ Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ))) =
          toCoreAsSmallEquiv (circleBase (Γ := Γ)) :=
        (congrArg ((secB : Γ ⥤ _) ⋙ ·) hvar_eq).symm.trans
          ((toCoreAsSmallEquiv_apply_comp_left secB (U.{1, 4}.var circleTy)).symm.trans
            (congrArg toCoreAsSmallEquiv hvar))
      have hm := Functor.congr_hom hcomp_eq g
      dsimp only [Functor.comp_map] at hm
      have hconst_eq : toCoreAsSmallEquiv (circleBase (Γ := Γ)) =
          (Functor.const ↑Γ).obj (⟨Bℤ, bzPt⟩ : PGrpd.{1, 1}) :=
        Equiv.apply_symm_apply _ _
      have hconst := Functor.congr_hom hconst_eq g
      have hP : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ)))).obj
          ((secB : Γ ⥤ _).obj x) = ⟨Bℤ, bzPt⟩ :=
        (Functor.congr_obj hcomp_eq x).trans (Functor.congr_obj hconst_eq x)
      have hQ : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ)))).obj
          ((secB : Γ ⥤ _).obj y) = ⟨Bℤ, bzPt⟩ :=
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
          ((secB : Γ ⥤ _).map g))
        (hm.trans ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) hconst).trans (by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl)))
        (circleTy_map_eq ((secB : Γ ⥤ _).map g).base)
    dsimp [circleRecSectionFunctor]
    rw [hint, zpowHom_zero, CategoryTheory.Functor.map_id, Category.id_comp]
    have hdisp := UnstructuredUniverse.sec_disp U.{1, 4} (circleTy (Γ := Γ)) circleBase circleBase_tp
    have hgm : ((U.{1, 4}.sec circleTy circleBase circleBase_tp).map g).base =
        eqToHom (by rw [U.sec_eq]; rfl) ≫ g ≫ eqToHom (by rw [U.sec_eq]; rfl) :=
      Functor.congr_hom hdisp g
    have haux : ∀ {x' y' : Γ} (hx : x' = x) (hy : y' = y) (g' : x' ⟶ y')
        (hg' : g' = eqToHom hx ≫ g ≫ eqToHom hy.symm),
        HEq (PGrpd.mapFiber' (UId.pt_tp b hb) g') ((toCoreAsSmallEquiv b).map g).fiber := by
      rintro _ _ rfl rfl _ rfl
      have hg : eqToHom rfl ≫ g ≫ eqToHom rfl = g := by simp
      rw [hg]
      exact PGrpd.mapFiber'_heq (UId.pt_tp b hb) g
    exact haux (by rw [U.sec_eq]; rfl) (by rw [U.sec_eq]; rfl) _ hgm

/-- Non-dependent recursion `circleRecTm : Γ ⟶ U.{1, 4}.Tm` of type `Pi (disp circleTy ≫ A)`. -/
def circleRecTm {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) :
    Γ ⟶ U.{1, 4}.Tm :=
  UMonomorphicPi.{1, 4}.lam (U.{1, 4}.disp circleTy ≫ A)
    (circleRecSection A b hb l hl) (circleRecSection_tp A b hb l hl)

lemma circleRecTm_tp {Γ : Ctx.{4}} (A : Γ ⟶ U.{1, 4}.Ty)
    (b : Γ ⟶ U.{1, 4}.Tm) (hb : b ≫ U.{1, 4}.tp = A)
    (l : Γ ⟶ U.{1, 4}.Tm) (hl : l ≫ U.{1, 4}.tp = UId.Id.{1, 4} b b hb hb) :
    circleRecTm A b hb l hl ≫ U.{1, 4}.tp =
      UMonomorphicPi.{1, 4}.Pi (U.{1, 4}.disp circleTy ≫ A) :=
  UMonomorphicPi.{1, 4}.lam_tp ..

end CircleRec

end GroupoidModel.Circle
