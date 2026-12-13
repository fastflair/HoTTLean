module

public import HoTTLean.Groupoids.UHom

/-!
# Natural Numbers (`Nat`, `zero`, `succ`, `natRec`) in `GroupoidModel.uHomSeq`

Constructs `NatSeq GroupoidModel.uHomSeq` by interpreting `Nat` as the constant discrete
groupoid `Discrete Nat` in `U.{0, 4}`, with large eliminator `natRec` into
`U.{v, max u v + 1}` for every universe level `v`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Functor.Groupoidal GroupoidModel

namespace GroupoidModel.NatType

universe v u

/-! ## Constant discrete `Nat` type, numerals, and fiber readout in `U.{0, u + 1}` -/

def natTy {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj (Grpd.of (Discrete Nat)))

def numeralTm (k : Nat) {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Tm :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj
    ⟨Grpd.of (Discrete Nat), Discrete.mk k⟩)

def zeroTm {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Tm :=
  numeralTm 0

lemma comp_natTy {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ natTy (Γ := Γ) = natTy (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (natTy (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma numeralTm_tp (k : Nat) {Γ : Ctx.{u + 1}} :
    numeralTm k (Γ := Γ) ≫ U.{0, u + 1}.tp = natTy (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv (numeralTm k) ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv natTy
  rw [numeralTm, natTy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma comp_numeralTm (k : Nat) {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ numeralTm k (Γ := Γ) = numeralTm k (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (numeralTm k (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma zeroTm_tp {Γ : Ctx.{u + 1}} : zeroTm (Γ := Γ) ≫ U.{0, u + 1}.tp = natTy (Γ := Γ) :=
  numeralTm_tp 0

lemma comp_zeroTm {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ zeroTm (Γ := Γ) = zeroTm (Γ := Δ) :=
  comp_numeralTm 0 σ

lemma natTm_forget {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) :
    toCoreAsSmallEquiv n ⋙ PGrpd.forgetToGrpd.{0, 0} =
      (Functor.const _).obj (Grpd.of (Discrete Nat)) := by
  have h := congrArg toCoreAsSmallEquiv hn
  change toCoreAsSmallEquiv n ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv natTy at h
  rw [natTy, Equiv.apply_symm_apply] at h
  exact h

def natVal {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) (x : Γ) : Nat :=
  have hobj : ((toCoreAsSmallEquiv n).obj x).base = Grpd.of (Discrete Nat) :=
    Functor.congr_obj (natTm_forget n hn) x
  (cast (congrArg (fun C : Grpd.{0, 0} => (C : Type 0)) hobj)
    ((toCoreAsSmallEquiv n).obj x).fiber).as

private lemma natVal_eq_of_hom {C D : Grpd.{0, 0}} (hC : C = Grpd.of (Discrete Nat))
    (hD : D = Grpd.of (Discrete Nat)) {a : C} {b : D}
    (f : (eqToHom (hC.trans hD.symm)).obj a ⟶ b) :
    (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hC) a).as =
    (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hD) b).as := by
  subst hC; subst hD
  exact Discrete.eq_of_hom f

lemma natVal_map {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) {x y : Γ} (g : x ⟶ y) :
    natVal n hn x = natVal n hn y := by
  have hforget := natTm_forget n hn
  have hx : ((toCoreAsSmallEquiv n).obj x).base = Grpd.of (Discrete Nat) :=
    Functor.congr_obj hforget x
  have hy : ((toCoreAsSmallEquiv n).obj y).base = Grpd.of (Discrete Nat) :=
    Functor.congr_obj hforget y
  have hmap := Functor.congr_hom hforget g
  have hbase : ((toCoreAsSmallEquiv n).map g).base = eqToHom (hx.trans hy.symm) := by
    refine hmap.trans ?_
    change eqToHom hx ≫ 𝟙 (Grpd.of (Discrete Nat)) ≫ eqToHom hy.symm = eqToHom (hx.trans hy.symm)
    rw [Category.id_comp, eqToHom_trans]
  have hfib := ((toCoreAsSmallEquiv n).map g).fiber
  rw [hbase] at hfib
  exact natVal_eq_of_hom hx hy hfib

lemma natVal_numeral (k : Nat) {Γ : Ctx.{u + 1}} (x : Γ) :
    natVal (Γ := Γ) (numeralTm k) (numeralTm_tp k) x = k := by
  dsimp [natVal]
  have h : toCoreAsSmallEquiv (numeralTm k (Γ := Γ)) =
      (Functor.const _).obj ⟨Grpd.of (Discrete Nat), Discrete.mk k⟩ :=
    Equiv.apply_symm_apply _ _
  have hpt : (toCoreAsSmallEquiv (numeralTm k (Γ := Γ))).obj x =
      ⟨Grpd.of (Discrete Nat), Discrete.mk k⟩ := Functor.congr_obj h x
  cases hpt
  rfl

lemma natVal_zero {Γ : Ctx.{u + 1}} (x : Γ) :
    natVal (Γ := Γ) zeroTm zeroTm_tp x = 0 :=
  natVal_numeral 0 x

lemma natVal_comp {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) (x : Δ) :
    natVal (σ ≫ n) (by rw [Category.assoc, hn, comp_natTy]) x = natVal n hn (σ.obj x) := by
  dsimp [natVal]
  have h : toCoreAsSmallEquiv (σ ≫ n) = σ ⋙ toCoreAsSmallEquiv n := rfl
  have hpt : (toCoreAsSmallEquiv (σ ≫ n)).obj x = (toCoreAsSmallEquiv n).obj (σ.obj x) :=
    Functor.congr_obj h x
  cases hpt
  rfl

/-! ## Successor in `U.{0, u + 1}` -/

def succFunctor {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) : Γ ⥤ PGrpd.{0, 0} where
  obj x := ⟨Grpd.of (Discrete Nat), Discrete.mk (natVal n hn x + 1)⟩
  map {x y} g := eqToHom (by rw [natVal_map n hn g])
  map_id _ := eqToHom_refl _ _
  map_comp _ _ := (eqToHom_trans _ _).symm

def succTm {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) : Γ ⟶ U.{0, u + 1}.Tm :=
  toCoreAsSmallEquiv.symm (succFunctor n hn)

lemma succTm_tp {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) :
    succTm n hn ≫ U.{0, u + 1}.tp = natTy (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv (succTm n hn) ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv natTy
  rw [succTm, natTy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {x y} g => ?_)
  have heq : ∀ {a b : Discrete Nat} (h : a = b),
      (eqToHom (congrArg (fun d : Discrete Nat => (⟨Grpd.of (Discrete Nat), d⟩ : PGrpd.{0, 0})) h)).base =
        𝟙 (Grpd.of (Discrete Nat)) := by
    rintro a _ rfl; rfl
  simp only [Functor.comp_map, succFunctor, PGrpd.forgetToGrpd, Functor.const_obj_map]
  exact heq (congrArg Discrete.mk (congrArg (· + 1) (natVal_map n hn g)))

lemma natVal_succ {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) (x : Γ) :
    natVal (succTm n hn) (succTm_tp n hn) x = natVal n hn x + 1 := by
  dsimp [natVal]
  have h : toCoreAsSmallEquiv (succTm n hn) = succFunctor n hn := Equiv.apply_symm_apply _ _
  have hpt : (toCoreAsSmallEquiv (succTm n hn)).obj x =
      ⟨Grpd.of (Discrete Nat), Discrete.mk (natVal n hn x + 1)⟩ := Functor.congr_obj h x
  cases hpt
  rfl

lemma comp_succTm {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) :
    σ ≫ succTm n hn = succTm (σ ≫ n) (by rw [Category.assoc, hn, comp_natTy]) := by
  have hnσ : (σ ≫ n) ≫ U.{0, u + 1}.tp = natTy := by rw [Category.assoc, hn, comp_natTy]
  apply toCoreAsSmallEquiv.injective
  refine (toCoreAsSmallEquiv_apply_comp_left σ (succTm n hn)).trans ?_
  refine (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp [succFunctor]
    exact congrArg (fun k => (⟨Grpd.of (Discrete Nat), Discrete.mk (k + 1)⟩ : PGrpd.{0, 0}))
      (natVal_comp σ n hn x).symm
  · intro x y g
    dsimp [succFunctor]
    exact ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm

lemma succTm_numeral (k : Nat) {Γ : Ctx.{u + 1}} :
    succTm (numeralTm k (Γ := Γ)) (numeralTm_tp k) = numeralTm (k + 1) (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  have h1 : toCoreAsSmallEquiv (succTm (numeralTm k (Γ := Γ)) (numeralTm_tp k)) =
      succFunctor (numeralTm k (Γ := Γ)) (numeralTm_tp k) := Equiv.apply_symm_apply _ _
  have h2 : toCoreAsSmallEquiv (numeralTm (k + 1) (Γ := Γ)) =
      (Functor.const _).obj ⟨Grpd.of (Discrete Nat), Discrete.mk (k + 1)⟩ := Equiv.apply_symm_apply _ _
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp [succFunctor]
    exact congrArg (fun m => (⟨Grpd.of (Discrete Nat), Discrete.mk (m + 1)⟩ : PGrpd.{0, 0}))
      (natVal_numeral k x)
  · intro x y g
    dsimp [succFunctor]
    exact ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

/-! ## Pointwise section agreement with constant numerals -/

set_option backward.isDefEq.respectTransparency false in
lemma sec_nat_eq_numeral_obj {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) (x : Γ) :
    (U.{0, u + 1}.sec natTy n hn).obj x =
      (U.{0, u + 1}.sec natTy (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x))).obj x := by
  have hfib_eq : ∀ {C : Grpd.{0, 0}} (hC : C = Grpd.of (Discrete Nat))
      (a₁ a₂ : C),
      (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hC) a₁).as =
      (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hC) a₂).as → a₁ = a₂ := by
    rintro _ rfl ⟨a₁⟩ ⟨a₂⟩ h; cases h; rfl
  have hsec_pt : ∀ (n' : Γ ⟶ U.{0, u + 1}.Tm)
      (hn' : n' ≫ U.{0, u + 1}.tp = natTy) (x : Γ),
      (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0))
        (Functor.congr_obj (Equiv.apply_symm_apply _ _) x :
          (toCoreAsSmallEquiv (natTy (Γ := Γ))).obj x = Grpd.of (Discrete Nat)))
        ((U.{0, u + 1}.sec natTy n' hn').obj x).fiber).as = natVal n' hn' x := by
    intro n' hn' x
    have hvar : (U.{0, u + 1}.sec natTy n' hn') ≫ U.{0, u + 1}.var natTy = n' :=
      UnstructuredUniverse.sec_var U.{0, u + 1} natTy n' hn'
    have hvar_obj : (toCoreAsSmallEquiv (U.{0, u + 1}.var natTy)).obj
        ((U.{0, u + 1}.sec natTy n' hn').obj x) = (toCoreAsSmallEquiv n').obj x :=
      Functor.congr_obj (congrArg toCoreAsSmallEquiv hvar) x
    have hvar_eq : toCoreAsSmallEquiv (U.{0, u + 1}.var (natTy (Γ := Γ))) =
        Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (natTy (Γ := Γ))) := by
      dsimp [U, GroupoidModel.U.var]
      exact Equiv.apply_symm_apply _ _
    rw [hvar_eq] at hvar_obj
    dsimp [natVal]
    have haux : ∀ {P Q : PGrpd.{0, 0}} (hPQ : P = Q)
        (hP : P.base = Grpd.of (Discrete Nat)) (hQ : Q.base = Grpd.of (Discrete Nat)),
        (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hP) P.fiber).as =
        (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hQ) Q.fiber).as := by
      rintro P _ rfl hP hQ; rfl
    exact haux hvar_obj
      (Functor.congr_obj
        (Equiv.apply_symm_apply _ _ :
          toCoreAsSmallEquiv (natTy (Γ := Γ)) = (Functor.const _).obj (Grpd.of (Discrete Nat))) x)
      (Functor.congr_obj (natTm_forget n' hn') x)
  have hC : (toCoreAsSmallEquiv (natTy (Γ := Γ))).obj x = Grpd.of (Discrete Nat) :=
    Functor.congr_obj (Equiv.apply_symm_apply _ _) x
  have hf1 := hsec_pt n hn x
  have hf2 := hsec_pt (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x)) x
  rw [natVal_numeral] at hf2
  have h1 := hfib_eq hC _ _ (hf1.trans hf2.symm)
  rw [U.sec_eq, U.sec_eq] at h1 ⊢
  refine Functor.Grothendieck.ext rfl ?_
  exact (congrArg (fun F : Cat.Hom _ _ => F.toFunctor.obj _)
    (CategoryTheory.Functor.map_id (toCoreAsSmallEquiv natTy ⋙ Grpd.forgetToCat) _)).trans h1

set_option backward.isDefEq.respectTransparency false in
lemma sec_nat_eq_numeral_map {Γ : Ctx.{u + 1}} (n : Γ ⟶ U.{0, u + 1}.Tm)
    (hn : n ≫ U.{0, u + 1}.tp = natTy) {x y : Γ} (g : x ⟶ y) :
    (U.{0, u + 1}.sec natTy n hn).map g =
      eqToHom (sec_nat_eq_numeral_obj n hn x) ≫
      (U.{0, u + 1}.sec natTy (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x))).map g ≫
      eqToHom (by rw [natVal_map n hn g]; exact (sec_nat_eq_numeral_obj n hn y).symm) := by
  apply Functor.Grothendieck.Hom.ext
  · exact (fun (a b : Discrete.Hom _ _) => by cases a; cases b; rfl) _ _
  · have hbase_sandwich : ∀ {a₁ a₂ b₁ b₂ : U.{0, u + 1}.ext (natTy (Γ := Γ))}
        (hA : a₁ = a₂) (m : a₂ ⟶ b₂) (hB : b₂ = b₁) (p : a₁ ⟶ b₁)
        (ha₁ : a₁.base = x) (ha₂ : a₂.base = x) (hb₁ : b₁.base = y) (hb₂ : b₂.base = y),
        p.base = eqToHom ha₁ ≫ g ≫ eqToHom hb₁.symm →
        m.base = eqToHom ha₂ ≫ g ≫ eqToHom hb₂.symm →
        p.base = (eqToHom hA ≫ m ≫ eqToHom hB).base := by
      rintro a₁ _ _ b₂ rfl m rfl p ha₁ ha₂ hb₁ hb₂ hp hm
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hp.trans hm.symm
    exact hbase_sandwich _ _ _ _
      (by rw [U.sec_eq]; rfl) (by rw [U.sec_eq]; rfl)
      (by rw [U.sec_eq]; rfl) (by rw [U.sec_eq]; rfl)
      (Functor.congr_hom (UnstructuredUniverse.sec_disp U.{0, u + 1} natTy n hn) g)
      (Functor.congr_hom (UnstructuredUniverse.sec_disp U.{0, u + 1} natTy
        (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x))) g)

/-! ## Iterated recursor on numerals and large `natRec` eliminator -/

lemma sec_numeral_comp_stepSubst {Γ : Ctx.{u + 1}} (k : Nat) :
    U.{0, u + 1}.sec (natTy (Γ := Γ)) (numeralTm k) (numeralTm_tp k) ≫
      U.{0, u + 1}.substCons (U.{0, u + 1}.disp natTy) natTy
        (succTm (U.{0, u + 1}.var natTy) (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
        (by rw [succTm_tp, comp_natTy]) =
      U.{0, u + 1}.sec (natTy (Γ := Γ)) (numeralTm (k + 1)) (numeralTm_tp (k + 1)) := by
  apply (U.{0, u + 1}.disp_pullback (natTy (Γ := Γ))).hom_ext
  · rw [Category.assoc, UnstructuredUniverse.substCons_var, UnstructuredUniverse.sec_var,
      comp_succTm]
    have hvar : U.{0, u + 1}.sec (natTy (Γ := Γ)) (numeralTm k) (numeralTm_tp k) ≫
        U.{0, u + 1}.var natTy = numeralTm k :=
      UnstructuredUniverse.sec_var ..
    have haux : ∀ (m : Γ ⟶ U.{0, u + 1}.Tm) (hm : m ≫ U.{0, u + 1}.tp = natTy),
        m = numeralTm k → succTm m hm = numeralTm (k + 1) := by
      rintro _ _ rfl
      exact succTm_numeral k
    exact haux _ _ hvar
  · rw [Category.assoc, UnstructuredUniverse.substCons_disp,
      UnstructuredUniverse.sec_disp, UnstructuredUniverse.sec_disp]

def natRecIterPair {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M) :
    (k : Nat) →
      { f : Γ ⟶ U.{v, max u v + 1}.Tm //
        f ≫ U.{v, max u v + 1}.tp =
          U.{0, max u v + 1}.sec natTy (numeralTm k) (numeralTm_tp k) ≫ M }
  | 0 => ⟨z, hz⟩
  | k + 1 =>
    let prev := natRecIterPair M z hz step hstep k
    ⟨U.{v, max u v + 1}.substCons
        (U.{0, max u v + 1}.sec natTy (numeralTm k) (numeralTm_tp k)) M prev.1 prev.2 ≫ step,
      by
        rw [Category.assoc, hstep, ← Category.assoc, ← Category.assoc,
          UnstructuredUniverse.substCons_disp, Category.assoc, ← Category.assoc _ _ M,
          sec_numeral_comp_stepSubst]⟩

def natRecIter {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (k : Nat) : Γ ⟶ U.{v, max u v + 1}.Tm :=
  (natRecIterPair M z hz step hstep k).1

lemma natRecIter_tp {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (k : Nat) :
    natRecIter M z hz step hstep k ≫ U.{v, max u v + 1}.tp =
      U.{0, max u v + 1}.sec natTy (numeralTm k) (numeralTm_tp k) ≫ M :=
  (natRecIterPair M z hz step hstep k).2

set_option backward.isDefEq.respectTransparency false in
lemma comp_natRecIter {Δ Γ : Ctx.{max u v + 1}} (σ : Δ ⟶ Γ)
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (hz' : (σ ≫ z) ≫ U.{v, max u v + 1}.tp =
      U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫
        (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M))
    (hstep' : (U.{v, max u v + 1}.substWk
          (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ)) M _ rfl ≫ step) ≫
        U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M) ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫
        (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M))
    (k : Nat) :
    σ ≫ natRecIter M z hz step hstep k =
      natRecIter (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M)
        (σ ≫ z) hz'
        (U.{v, max u v + 1}.substWk
          (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ)) M _ rfl ≫ step)
        hstep' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [natRecIter, natRecIterPair]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply (U.{v, max u v + 1}.disp_pullback M).hom_ext
    · rw [Category.assoc, UnstructuredUniverse.substCons_var,
        Category.assoc, UnstructuredUniverse.substWk_var, UnstructuredUniverse.substCons_var]
      exact ih
    · rw [Category.assoc, UnstructuredUniverse.substCons_disp,
        Category.assoc, UnstructuredUniverse.substWk_disp, ← Category.assoc,
        UnstructuredUniverse.substCons_disp]
      apply (U.{0, max u v + 1}.disp_pullback (natTy (Γ := Γ))).hom_ext
      · rw [Category.assoc, UnstructuredUniverse.sec_var, Category.assoc,
          UnstructuredUniverse.substWk_var, UnstructuredUniverse.sec_var, comp_numeralTm]
      · rw [Category.assoc, UnstructuredUniverse.sec_disp, Category.comp_id, Category.assoc,
          UnstructuredUniverse.substWk_disp, ← Category.assoc, UnstructuredUniverse.sec_disp,
          Category.id_comp]

/-- Pointwise recursion functor `Γ ⥤ PGrpd.{v, v}` along a `Nat`-valued section `n`. -/
def natRecFunctor {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max u v + 1}.Tm) (hn : n ≫ U.{0, max u v + 1}.tp = natTy) :
    Γ ⥤ PGrpd.{v, v} where
  obj x := (toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x))).obj x
  map {x y} g :=
    (toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x))).map g ≫
      eqToHom (by rw [natVal_map n hn g])
  map_id x := by simp
  map_comp {x y w} g₁ g₂ := by
    have haux : ∀ (k₁ k₂ k₃ : Nat) (h12 : k₁ = k₂) (h23 : k₂ = k₃),
        (toCoreAsSmallEquiv (natRecIter M z hz step hstep k₁)).map (g₁ ≫ g₂) ≫
          eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj w)
            (h12.trans h23)) =
        ((toCoreAsSmallEquiv (natRecIter M z hz step hstep k₁)).map g₁ ≫
          eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj y)
            h12)) ≫
        ((toCoreAsSmallEquiv (natRecIter M z hz step hstep k₂)).map g₂ ≫
          eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj w)
            h23)) := by
      rintro k _ _ rfl rfl
      simp
    exact haux _ _ _ (natVal_map n hn g₁) (natVal_map n hn g₂)

def natRecU {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max u v + 1}.Tm) (hn : n ≫ U.{0, max u v + 1}.tp = natTy) :
    Γ ⟶ U.{v, max u v + 1}.Tm :=
  toCoreAsSmallEquiv.symm (natRecFunctor M z hz step hstep n hn)

set_option backward.isDefEq.respectTransparency false in
lemma natRecU_tp {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max u v + 1}.Tm) (hn : n ≫ U.{0, max u v + 1}.tp = natTy) :
    natRecU M z hz step hstep n hn ≫ U.{v, max u v + 1}.tp =
      U.{0, max u v + 1}.sec natTy n hn ≫ M := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv (natRecU M z hz step hstep n hn) ⋙ PGrpd.forgetToGrpd.{v, v} =
    U.{0, max u v + 1}.sec natTy n hn ⋙ toCoreAsSmallEquiv M
  rw [natRecU, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp [natRecFunctor]
    have ht : toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x)) ⋙
          PGrpd.forgetToGrpd.{v, v} =
        U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x)) ⋙
          toCoreAsSmallEquiv M :=
      congrArg toCoreAsSmallEquiv (natRecIter_tp M z hz step hstep (natVal n hn x))
    exact (Functor.congr_obj ht x).trans
      (congrArg (toCoreAsSmallEquiv M).obj (sec_nat_eq_numeral_obj n hn x).symm)
  · intro x y g
    have ht : toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x)) ⋙
          PGrpd.forgetToGrpd.{v, v} =
        U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x)) ⋙
          toCoreAsSmallEquiv M :=
      congrArg toCoreAsSmallEquiv (natRecIter_tp M z hz step hstep (natVal n hn x))
    have hmap : ((toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x))).map g).base =
        eqToHom (Functor.congr_obj ht x) ≫
          (toCoreAsSmallEquiv M).map
            ((U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x))
              (numeralTm_tp (natVal n hn x))).map g) ≫
          eqToHom (Functor.congr_obj ht y).symm :=
      Functor.congr_hom ht g
    dsimp [natRecFunctor]
    simp only [Functor.map_comp, eqToHom_map]
    rw [sec_nat_eq_numeral_map n hn g, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change ((toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x))).map g).base ≫
        eqToHom _ =
      eqToHom _ ≫ (eqToHom _ ≫
        (toCoreAsSmallEquiv M).map
          ((U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x))
            (numeralTm_tp (natVal n hn x))).map g) ≫
        eqToHom _) ≫ eqToHom _
    exact (congrArg (· ≫ eqToHom _) hmap).trans (by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])

set_option backward.isDefEq.respectTransparency false in
lemma natRecU_zero {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M) :
    natRecU M z hz step hstep zeroTm zeroTm_tp = z := by
  apply toCoreAsSmallEquiv.injective
  rw [natRecU, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp [natRecFunctor]
    rw [natVal_zero]; rfl
  · intro x y g
    dsimp [natRecFunctor]
    have haux : ∀ (k₁ k₂ : Nat) (h1 : k₁ = 0) (h2 : k₂ = 0) (h12 : k₁ = k₂),
        (toCoreAsSmallEquiv (natRecIter M z hz step hstep k₁)).map g ≫
          eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj y) h12) =
        eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj x) h1) ≫
        (toCoreAsSmallEquiv z).map g ≫
        eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj y) h2).symm := by
      rintro _ _ rfl rfl _
      dsimp only [natRecIter, natRecIterPair]
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact haux _ _ (natVal_zero x) (natVal_zero y) (natVal_map zeroTm zeroTm_tp g)

set_option backward.isDefEq.respectTransparency false in
lemma natRecU_succ {Γ : Ctx.{max u v + 1}}
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max u v + 1}.Tm) (hn : n ≫ U.{0, max u v + 1}.tp = natTy) :
    natRecU M z hz step hstep (succTm n hn) (succTm_tp n hn) =
      U.{v, max u v + 1}.substCons (U.{0, max u v + 1}.sec natTy n hn) M
        (natRecU M z hz step hstep n hn) (natRecU_tp M z hz step hstep n hn) ≫ step := by
  let S : Γ ⟶ U.{v, max u v + 1}.ext M :=
    U.{v, max u v + 1}.substCons (U.{0, max u v + 1}.sec natTy n hn) M
      (natRecU M z hz step hstep n hn) (natRecU_tp M z hz step hstep n hn)
  let Sk (k : Nat) : Γ ⟶ U.{v, max u v + 1}.ext M :=
    U.{v, max u v + 1}.substCons (U.{0, max u v + 1}.sec natTy (numeralTm k) (numeralTm_tp k)) M
      (natRecIter M z hz step hstep k) (natRecIter_tp M z hz step hstep k)
  have hS_obj : ∀ x : Γ, S.obj x = (Sk (natVal n hn x)).obj x := by
    intro x
    have hdisp1 : (S ≫ U.{v, max u v + 1}.disp M) = U.{0, max u v + 1}.sec natTy n hn :=
      UnstructuredUniverse.substCons_disp ..
    have hdisp2 : (Sk (natVal n hn x) ≫ U.{v, max u v + 1}.disp M) =
        U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x)) :=
      UnstructuredUniverse.substCons_disp ..
    have hbase : (S.obj x).base = ((Sk (natVal n hn x)).obj x).base :=
      (Functor.congr_obj hdisp1 x).trans
        ((sec_nat_eq_numeral_obj n hn x).trans (Functor.congr_obj hdisp2 x).symm)
    have hvar1 : (S ≫ U.{v, max u v + 1}.var M) = natRecU M z hz step hstep n hn :=
      UnstructuredUniverse.substCons_var ..
    have hvar2 : (Sk (natVal n hn x) ≫ U.{v, max u v + 1}.var M) =
        natRecIter M z hz step hstep (natVal n hn x) :=
      UnstructuredUniverse.substCons_var ..
    have hvar_eq : toCoreAsSmallEquiv (U.{v, max u v + 1}.var M) =
        Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M) := by
      dsimp [U, GroupoidModel.U.var]
      exact Equiv.apply_symm_apply _ _
    have hp1 : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).obj (S.obj x) =
        (toCoreAsSmallEquiv (natRecU M z hz step hstep n hn)).obj x := by
      have h := (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left S (U.{v, max u v + 1}.var M)) x).symm.trans
        (Functor.congr_obj (congrArg toCoreAsSmallEquiv hvar1) x)
      rw [hvar_eq] at h; exact h
    have hp2 : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).obj ((Sk (natVal n hn x)).obj x) =
        (toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x))).obj x := by
      have h := (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left (Sk (natVal n hn x)) (U.{v, max u v + 1}.var M)) x).symm.trans
        (Functor.congr_obj (congrArg toCoreAsSmallEquiv hvar2) x)
      rw [hvar_eq] at h; exact h
    have hrec_obj : (toCoreAsSmallEquiv (natRecU M z hz step hstep n hn)).obj x =
        (toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x))).obj x := by
      rw [natRecU, Equiv.apply_symm_apply]; rfl
    have hpt : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).obj (S.obj x) =
        (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).obj ((Sk (natVal n hn x)).obj x) :=
      hp1.trans (hrec_obj.trans hp2.symm)
    have hfib_helper : ∀ {A B : U.{v, max u v + 1}.ext M}
        (hb : A.base = B.base)
        (hp : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).obj A =
              (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).obj B),
        A = B := by
      intro A B hb hp
      cases A with | mk a₁ f₁ =>
      cases B with | mk a₂ f₂ =>
      dsimp at hb
      subst hb
      cases hp
      rfl
    exact hfib_helper hbase hpt
  have hS_map : ∀ {x y : Γ} (g : x ⟶ y),
      S.map g =
        eqToHom (hS_obj x) ≫
        (Sk (natVal n hn x)).map g ≫
        eqToHom (by rw [natVal_map n hn g]; exact (hS_obj y).symm) := by
    intro x y g
    have hdisp1 : (S ≫ U.{v, max u v + 1}.disp M) = U.{0, max u v + 1}.sec natTy n hn :=
      UnstructuredUniverse.substCons_disp ..
    have hdisp2 : (Sk (natVal n hn x) ≫ U.{v, max u v + 1}.disp M) =
        U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x)) (numeralTm_tp (natVal n hn x)) :=
      UnstructuredUniverse.substCons_disp ..
    have hvar1 : (S ≫ U.{v, max u v + 1}.var M) = natRecU M z hz step hstep n hn :=
      UnstructuredUniverse.substCons_var ..
    have hvar2 : (Sk (natVal n hn x) ≫ U.{v, max u v + 1}.var M) =
        natRecIter M z hz step hstep (natVal n hn x) :=
      UnstructuredUniverse.substCons_var ..
    have hvar_eq : toCoreAsSmallEquiv (U.{v, max u v + 1}.var M) =
        Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M) := by
      dsimp [U, GroupoidModel.U.var]
      exact Equiv.apply_symm_apply _ _
    have hbase : (S.map g).base =
        (eqToHom (hS_obj x) ≫ (Sk (natVal n hn x)).map g ≫
          eqToHom (by rw [natVal_map n hn g]; exact (hS_obj y).symm)).base := by
      have hm1 := Functor.congr_hom hdisp1 g
      have hm2 := Functor.congr_hom hdisp2 g
      have hsec := sec_nat_eq_numeral_map n hn g
      have hbase_eq : ∀ {a₁ a₂ b₁ b₂ : U.{v, max u v + 1}.ext M}
          (hA : a₁ = a₂) (m : a₂ ⟶ b₂) (hB : b₂ = b₁),
          (eqToHom hA ≫ m ≫ eqToHom hB).base =
            eqToHom (congrArg Functor.Grothendieck.base hA) ≫ m.base ≫
              eqToHom (congrArg Functor.Grothendieck.base hB) := by
        rintro a₁ _ _ b₂ rfl m rfl; simp
      rw [hbase_eq]
      refine hm1.trans ?_
      rw [hsec]
      refine (congrArg (fun q => eqToHom _ ≫ (eqToHom _ ≫ q ≫ eqToHom _) ≫ eqToHom _)
        (show (U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x))
            (numeralTm_tp (natVal n hn x))).map g =
            eqToHom (Functor.congr_obj hdisp2 x).symm ≫ ((Sk (natVal n hn x)).map g).base ≫
              eqToHom (Functor.congr_obj hdisp2 y) by
          have hm2' : ((Sk (natVal n hn x)).map g).base =
              eqToHom (Functor.congr_obj hdisp2 x) ≫
                (U.{0, max u v + 1}.sec natTy (numeralTm (natVal n hn x))
                  (numeralTm_tp (natVal n hn x))).map g ≫
                eqToHom (Functor.congr_obj hdisp2 y).symm := hm2
          rw [hm2']; simp [Category.assoc])).trans ?_
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hrec_map : (toCoreAsSmallEquiv (natRecU M z hz step hstep n hn)).map g =
        eqToHom (by rw [natRecU, Equiv.apply_symm_apply]; rfl) ≫
        (toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn x))).map g ≫
        eqToHom (by rw [natRecU, Equiv.apply_symm_apply]; dsimp [natRecFunctor]; rw [natVal_map n hn g]) := by
      have heq : toCoreAsSmallEquiv (natRecU M z hz step hstep n hn) =
          natRecFunctor M z hz step hstep n hn := Equiv.apply_symm_apply _ _
      have h := Functor.congr_hom heq g
      refine h.trans ?_
      dsimp [natRecFunctor]
      simp only [Category.comp_id]
    have htoP_map : (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).map (S.map g) =
        (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).map
          (eqToHom (hS_obj x) ≫ (Sk (natVal n hn x)).map g ≫
            eqToHom (by rw [natVal_map n hn g]; exact (hS_obj y).symm)) := by
      have hm1 := Functor.congr_hom
        ((congrArg (S ⋙ ·) hvar_eq).symm.trans
          ((toCoreAsSmallEquiv_apply_comp_left S (U.{v, max u v + 1}.var M)).symm.trans
            (congrArg toCoreAsSmallEquiv hvar1))) g
      have hm2 := Functor.congr_hom
        ((congrArg (Sk (natVal n hn x) ⋙ ·) hvar_eq).symm.trans
          ((toCoreAsSmallEquiv_apply_comp_left (Sk (natVal n hn x)) (U.{v, max u v + 1}.var M)).symm.trans
            (congrArg toCoreAsSmallEquiv hvar2))) g
      dsimp only [Functor.comp_map] at hm1 hm2
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hm1, hm2, hrec_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hhom_ext : ∀ {A B : U.{v, max u v + 1}.ext M} (f₁ f₂ : A ⟶ B),
        f₁.base = f₂.base →
        (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).map f₁ =
          (Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv M)).map f₂ →
        f₁ = f₂ := by
      intro A B f₁ f₂ hb hp
      rcases f₁ with ⟨b₁, fib₁⟩
      rcases f₂ with ⟨b₂, fib₂⟩
      dsimp at hb
      subst hb
      cases hp
      rfl
    exact hhom_ext _ _ hbase htoP_map
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv (natRecU M z hz step hstep (succTm n hn) (succTm_tp n hn)) =
    S ⋙ toCoreAsSmallEquiv step
  rw [natRecU, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp only [natRecFunctor, Functor.comp_obj]
    rw [natVal_succ]
    change (toCoreAsSmallEquiv (Sk (natVal n hn x) ≫ step)).obj x =
      (toCoreAsSmallEquiv step).obj (S.obj x)
    exact congrArg (toCoreAsSmallEquiv step).obj (hS_obj x).symm
  · intro x y g
    dsimp only [natRecFunctor, Functor.comp_map]
    have haux : ∀ (k₁ k₂ : Nat) (h1 : k₁ = natVal n hn x + 1) (h2 : k₂ = natVal n hn y + 1)
        (h12 : k₁ = k₂),
        (toCoreAsSmallEquiv (natRecIter M z hz step hstep k₁)).map g ≫
          eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj y) h12) =
        eqToHom ((congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj x) h1).trans
          (congrArg (toCoreAsSmallEquiv step).obj (hS_obj x).symm)) ≫
        (toCoreAsSmallEquiv step).map (S.map g) ≫
        eqToHom ((congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj y) h2).trans
          (congrArg (toCoreAsSmallEquiv step).obj (hS_obj y).symm)).symm := by
      rintro _ _ rfl rfl h12
      rw [hS_map g, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      have hs : ∀ {a b c d e : PGrpd.{v, v}} (m : a ⟶ b) (p1 : b = c)
          (q1 : a = d) (q2 : d = a) (r1 : b = e) (r2 : e = c),
          m ≫ eqToHom p1 = eqToHom q1 ≫ (eqToHom q2 ≫ m ≫ eqToHom r1) ≫ eqToHom r2 := by
        rintro a b _ _ _ m rfl rfl _ rfl _; simp
      exact hs ((toCoreAsSmallEquiv step).map ((Sk (natVal n hn x)).map g)) _ _ _ _ _
    exact haux _ _ (natVal_succ n hn x) (natVal_succ n hn y) (natVal_map (succTm n hn) (succTm_tp n hn) g)

lemma comp_natRecU {Δ Γ : Ctx.{max u v + 1}} (σ : Δ ⟶ Γ)
    (M : U.{0, max u v + 1}.ext (natTy (Γ := Γ)) ⟶ U.{v, max u v + 1}.Ty)
    (z : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hz : z ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫ M)
    (step : U.{v, max u v + 1}.ext M ⟶ U.{v, max u v + 1}.Tm)
    (hstep : step ≫ U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp M ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max u v + 1}.Tm) (hn : n ≫ U.{0, max u v + 1}.tp = natTy)
    (hz' : (σ ≫ z) ≫ U.{v, max u v + 1}.tp =
      U.{0, max u v + 1}.sec natTy zeroTm zeroTm_tp ≫
        (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M))
    (hstep' : (U.{v, max u v + 1}.substWk
          (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ)) M _ rfl ≫ step) ≫
        U.{v, max u v + 1}.tp =
      U.{v, max u v + 1}.disp (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M) ≫
        U.{0, max u v + 1}.substCons (U.{0, max u v + 1}.disp natTy) natTy
          (succTm (U.{0, max u v + 1}.var natTy)
            (by rw [UnstructuredUniverse.var_tp, comp_natTy]))
          (by rw [succTm_tp, comp_natTy]) ≫
        (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M))
    (hn' : (σ ≫ n) ≫ U.{0, max u v + 1}.tp = natTy) :
    σ ≫ natRecU M z hz step hstep n hn =
      natRecU (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M)
        (σ ≫ z) hz'
        (U.{v, max u v + 1}.substWk
          (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ)) M _ rfl ≫ step)
        hstep' (σ ≫ n) hn' := by
  let Mσ := U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ) ≫ M
  let stepσ := U.{v, max u v + 1}.substWk
    (U.{0, max u v + 1}.substWk σ natTy natTy (comp_natTy σ)) M _ rfl ≫ step
  apply toCoreAsSmallEquiv.injective
  refine (toCoreAsSmallEquiv_apply_comp_left σ (natRecU M z hz step hstep n hn)).trans ?_
  refine (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp only [Functor.comp_obj, natRecFunctor]
    have hc := comp_natRecIter σ M z hz step hstep hz' hstep' (natVal n hn (σ.obj x))
    have h1 := Functor.congr_obj (congrArg toCoreAsSmallEquiv hc) x
    have h2 : natVal (σ ≫ n) hn' x = natVal n hn (σ.obj x) := natVal_comp σ n hn x
    rw [h2]
    exact h1
  · intro x y g
    dsimp only [Functor.comp_map, natRecFunctor]
    have hc := comp_natRecIter σ M z hz step hstep hz' hstep' (natVal n hn (σ.obj x))
    have hm := Functor.congr_hom (congrArg toCoreAsSmallEquiv hc) g
    have haux : ∀ (k₁ k₂ : Nat) (h1 : k₁ = natVal n hn (σ.obj x)) (h2 : k₂ = natVal n hn (σ.obj y))
        (h12 : k₁ = k₂),
        (toCoreAsSmallEquiv (natRecIter M z hz step hstep (natVal n hn (σ.obj x)))).map (σ.map g) ≫
          eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter M z hz step hstep k)).obj (σ.obj y))
            (natVal_map n hn (σ.map g))) =
        eqToHom ((Functor.congr_obj (congrArg toCoreAsSmallEquiv hc) x).trans
          (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter Mσ (σ ≫ z) hz' stepσ hstep' k)).obj x) h1.symm)) ≫
        ((toCoreAsSmallEquiv (natRecIter Mσ (σ ≫ z) hz' stepσ hstep' k₁)).map g ≫
          eqToHom (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter Mσ (σ ≫ z) hz' stepσ hstep' k)).obj y) h12)) ≫
        eqToHom ((Functor.congr_obj (congrArg toCoreAsSmallEquiv
            (comp_natRecIter σ M z hz step hstep hz' hstep' (natVal n hn (σ.obj y)))) y).trans
          (congrArg (fun k => (toCoreAsSmallEquiv (natRecIter Mσ (σ ≫ z) hz' stepσ hstep' k)).obj y) h2.symm)).symm := by
      rintro _ _ rfl rfl h12
      have hs2 : ∀ {a b c d e f : PGrpd.{v, v}} (m : a ⟶ b) (m' : d ⟶ e)
          (p1 : b = c) (q1 : a = d) (q2 : e = f) (q3 : f = c) (r2 : e = b),
          m = eqToHom q1 ≫ m' ≫ eqToHom r2 →
          m ≫ eqToHom p1 = eqToHom q1 ≫ (m' ≫ eqToHom q2) ≫ eqToHom q3 := by
        rintro a b _ _ _ _ m m' rfl rfl rfl _ _ h; rw [h]; simp
      exact hs2 _ _ _ _ _ _ _ hm
    exact haux _ _ (natVal_comp σ n hn x) (natVal_comp σ n hn y) (natVal_map (σ ≫ n) hn' g)

end GroupoidModel.NatType

namespace GroupoidModel

open NatType

instance : uHomSeq.NatSeq where
  nat := natTy.{3}
  comp_nat := comp_natTy.{3}
  zero := zeroTm.{3}
  zero_tp := zeroTm_tp.{3}
  comp_zero := comp_zeroTm.{3}
  succ := succTm.{3}
  succ_tp := succTm_tp.{3}
  comp_succ := comp_succTm.{3}
  natRec
    | 0, _, M, z, hz, step, hstep, n, hn => natRecU.{0, 3} M z hz step hstep n hn
    | 1, _, M, z, hz, step, hstep, n, hn => natRecU.{1, 3} M z hz step hstep n hn
    | 2, _, M, z, hz, step, hstep, n, hn => natRecU.{2, 3} M z hz step hstep n hn
    | 3, _, M, z, hz, step, hstep, n, hn => natRecU.{3, 3} M z hz step hstep n hn
    | _ + 4, jlen, _, _, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  natRec_tp {j} jlen Γ M z hz step hstep n hn := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => natRecU_tp.{0, 3} M z hz step hstep n hn
    | 1, _, M, z, hz, step, hstep => natRecU_tp.{1, 3} M z hz step hstep n hn
    | 2, _, M, z, hz, step, hstep => natRecU_tp.{2, 3} M z hz step hstep n hn
    | 3, _, M, z, hz, step, hstep => natRecU_tp.{3, 3} M z hz step hstep n hn
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  natRec_zero {j} jlen Γ M z hz step hstep := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => natRecU_zero.{0, 3} M z hz step hstep
    | 1, _, M, z, hz, step, hstep => natRecU_zero.{1, 3} M z hz step hstep
    | 2, _, M, z, hz, step, hstep => natRecU_zero.{2, 3} M z hz step hstep
    | 3, _, M, z, hz, step, hstep => natRecU_zero.{3, 3} M z hz step hstep
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  natRec_succ {j} jlen Γ M z hz step hstep n hn := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => natRecU_succ.{0, 3} M z hz step hstep n hn
    | 1, _, M, z, hz, step, hstep => natRecU_succ.{1, 3} M z hz step hstep n hn
    | 2, _, M, z, hz, step, hstep => natRecU_succ.{2, 3} M z hz step hstep n hn
    | 3, _, M, z, hz, step, hstep => natRecU_succ.{3, 3} M z hz step hstep n hn
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  comp_natRec {j} jlen Δ Γ σ M z hz step hstep n hn := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => comp_natRecU.{0, 3} σ M z hz step hstep n hn _ _ _
    | 1, _, M, z, hz, step, hstep => comp_natRecU.{1, 3} σ M z hz step hstep n hn _ _ _
    | 2, _, M, z, hz, step, hstep => comp_natRecU.{2, 3} σ M z hz step hstep n hn _ _ _
    | 3, _, M, z, hz, step, hstep => comp_natRecU.{3, 3} σ M z hz step hstep n hn _ _ _
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega

end GroupoidModel
