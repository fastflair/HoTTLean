module

public import HoTTLean.Groupoids.UHom

/-!
# Set-Univalent Groupoid Model (`SetModel`)

Constructs a Hofmann–Streicher `UHomSeq Ctx.{4}` whose lowest universe `uHomSeq[0]` classifies
**small sets (discrete groupoids)** `Core (AsSmall.{4} (Type 0))` inside `Grpd.{4, 4}`, while
higher universes `uHomSeq[1..3]` remain the full groupoid universes `GroupoidModel.U.{1..3, 4}`.

Because level 0 classifies `Type 0` and its morphisms in `Core (AsSmall.{1} (Type 0))` are
bijections `A ≃ B`, the level-1 identity type `Identity A B` for `A, B : Type` is literally
`Discrete (A ≃ B)`. Thus `SetModel.uHomSeq` simultaneously satisfies all three `HoTT0` axioms:
- `HoTT0.isGrpd₀_all` (every set is 0-truncated, hence 1-truncated),
- `HoTT0.funext₀₀` (strict function extensionality on sets), and
- `HoTT0.setUv₀₀` (univalence for sets, HoTT Book Axiom 2.10.3).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Functor.Groupoidal GroupoidModel

namespace GroupoidModel.SetModel

/-! ## Level-0 Set Universe `DiscreteU` -/

/-- Functor embedding small types (`Type 0`) as discrete groupoids in `Grpd.{0, 0}`. -/
def discreteFunctor : Type 0 ⥤ Grpd.{0, 0} where
  obj X := Grpd.of (Discrete X)
  map f := Discrete.functor (fun x => Discrete.mk (f x))
  map_id _ := Discrete.functor_ext (fun _ => rfl)
  map_comp _ _ := Discrete.functor_ext (fun _ => rfl)

/-- Embedding of the groupoid of small sets (`Core (AsSmall (Type 0))`) into `U.{0, 4}.Ty`. -/
def embedTy : Ctx.coreAsSmall.{0, 4} (Type 0) ⟶ U.{0, 4}.Ty :=
  Ctx.coreAsSmallFunctor.{0, 0, 4} discreteFunctor

/-- The unstructured universe of small sets, obtained by pulling back `U.{0, 4}` along `embedTy`. -/
@[simps]
def DiscreteU : UnstructuredUniverse Ctx.{4} where
  Tm := U.{0, 4}.ext embedTy
  Ty := Ctx.coreAsSmall.{0, 4} (Type 0)
  tp := U.{0, 4}.disp embedTy
  ext A := U.{0, 4}.ext (A ≫ embedTy)
  disp A := U.{0, 4}.disp (A ≫ embedTy)
  var A := (U.{0, 4}.disp_pullback embedTy).lift (U.{0, 4}.var (A ≫ embedTy))
    (U.{0, 4}.disp (A ≫ embedTy) ≫ A)
    ((U.{0, 4}.var_tp (A ≫ embedTy)).trans (Category.assoc ..).symm)
  disp_pullback A :=
    IsPullback.of_right' (U.{0, 4}.disp_pullback (A ≫ embedTy)) (U.{0, 4}.disp_pullback embedTy)

/-- Pullback morphism embedding `DiscreteU` into `GroupoidModel.U.{0, 4}`. -/
def embed : Hom DiscreteU U.{0, 4} where
  mapTm := U.{0, 4}.var embedTy
  mapTy := embedTy
  pb := U.{0, 4}.disp_pullback embedTy

@[simp] lemma embed_mapTy : embed.mapTy = embedTy := rfl
@[simp] lemma embed_mapTm : embed.mapTm = U.{0, 4}.var embedTy := rfl

lemma DiscreteU_var_comp_embed {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) :
    DiscreteU.var A ≫ embed.mapTm = U.{0, 4}.var (A ≫ embed.mapTy) :=
  (U.{0, 4}.disp_pullback embedTy).lift_fst ..

lemma DiscreteU_substWk_eq {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ DiscreteU.Ty) {σA : Δ ⟶ DiscreteU.Ty} (eq : σ ≫ A = σA) :
    DiscreteU.substWk σ A σA eq =
      U.{0, 4}.substWk σ (A ≫ embed.mapTy) (σA ≫ embed.mapTy)
        (by rw [← Category.assoc σ A embed.mapTy, eq]) := by
  apply (U.{0, 4}.disp_pullback (A ≫ embed.mapTy)).hom_ext
  · have h1 : DiscreteU.substWk σ A σA eq ≫ U.{0, 4}.var (A ≫ embed.mapTy) = U.{0, 4}.var (σA ≫ embed.mapTy) := by
      rw [← DiscreteU_var_comp_embed A, ← Category.assoc, substWk_var, DiscreteU_var_comp_embed σA]
    exact h1.trans (substWk_var U.{0, 4} σ (A ≫ embed.mapTy) (σA ≫ embed.mapTy) _).symm
  · exact (substWk_disp DiscreteU σ A σA eq).trans
      (substWk_disp U.{0, 4} σ (A ≫ embed.mapTy) (σA ≫ embed.mapTy) _).symm

lemma DiscreteU_sec_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (t : Γ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = A) :
    DiscreteU.sec A t ht =
      U.{0, 4}.sec (A ≫ embed.mapTy) (t ≫ embed.mapTm)
        (by rw [Category.assoc t embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc t, ht]) := by
  apply (U.{0, 4}.disp_pullback (A ≫ embed.mapTy)).hom_ext
  · have h1 : DiscreteU.sec A t ht ≫ U.{0, 4}.var (A ≫ embed.mapTy) = t ≫ embed.mapTm := by
      rw [← DiscreteU_var_comp_embed A, ← Category.assoc, sec_var]
    exact h1.trans (sec_var U.{0, 4} (A ≫ embed.mapTy) (t ≫ embed.mapTm) _).symm
  · exact (sec_disp DiscreteU A t ht).trans
      (sec_disp U.{0, 4} (A ≫ embed.mapTy) (t ≫ embed.mapTm) _).symm

lemma DiscreteU_substCons_eq {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ DiscreteU.Ty) (t : Δ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = σ ≫ A) :
    DiscreteU.substCons σ A t ht =
      U.{0, 4}.substCons σ (A ≫ embed.mapTy) (t ≫ embed.mapTm)
        (by rw [Category.assoc t embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc t, ht, Category.assoc]) := by
  apply (U.{0, 4}.disp_pullback (A ≫ embed.mapTy)).hom_ext
  · have h1 : DiscreteU.substCons σ A t ht ≫ U.{0, 4}.var (A ≫ embed.mapTy) = t ≫ embed.mapTm := by
      rw [← DiscreteU_var_comp_embed A, ← Category.assoc, substCons_var]
    exact h1.trans (substCons_var U.{0, 4} σ (A ≫ embed.mapTy) (t ≫ embed.mapTm) _).symm
  · exact (substCons_disp DiscreteU σ A t ht).trans
      (substCons_disp U.{0, 4} σ (A ≫ embed.mapTy) (t ≫ embed.mapTm) _).symm

lemma grothendieck_eqToHom_base {Γ : Type 4} [Groupoid.{4} Γ] {F : Γ ⥤ Cat.{0, 0}}
    {x : Γ} {a b : F.obj x} (h : (⟨x, a⟩ : Functor.Grothendieck F) = ⟨x, b⟩) :
    (eqToHom h).base = 𝟙 x := by
  have h2 : a = b := by cases h; rfl
  subst h2; rfl

lemma DiscreteU_substWk_eq_pre {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty) :
    DiscreteU.substWk σ A (σ ≫ A) rfl =
      pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ := by
  rw [DiscreteU_substWk_eq]
  erw [U.substWk_eq]
  change map (eqToHom rfl) ⋙ pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ = _
  rw [eqToHom_refl, map_id_eq]
  rfl

/-! ## Russell Universe Embedding `DiscreteU ⟶ U.{1, 4}` -/

/-- Code for the universe of small sets `Core (AsSmall.{1} (Type 0))` in `U.{1, 4}`. -/
def asSmallSetClosedType : (𝟭_ Ctx.{4}) ⟶ U.{1, 4}.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj
    (Grpd.of (Core (AsSmall.{1} (Type 0)))))

set_option backward.isDefEq.respectTransparency false in
def isoExtAsSmallSetHom :
    Core (AsSmall.{4} (Type 0)) ⥤
      ∫(toCoreAsSmallEquiv asSmallSetClosedType) where
  obj X := objMk ⟨⟨⟩⟩ ⟨AsSmall.up.obj.{_, _, 1} (AsSmall.down.obj X.of)⟩
  map {X Y} F := homMk (𝟙 _) ⟨{
    hom := AsSmall.up.map.{_, _, 1} (AsSmall.down.map F.iso.hom)
    inv := AsSmall.up.map.{_, _, 1} (AsSmall.down.map F.iso.inv)
    hom_inv_id := by
      simp only [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id]
      rfl
    inv_hom_id := by
      simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
      rfl }⟩

def isoExtAsSmallSetInv :
    ∫(toCoreAsSmallEquiv asSmallSetClosedType) ⥤
      Core (AsSmall.{4} (Type 0)) where
  obj X := ⟨AsSmall.up.obj (AsSmall.down.obj.{_, _, 1} X.fiber.of)⟩
  map {X Y} F := ⟨(AsSmall.down ⋙ AsSmall.up).mapIso F.fiber.iso⟩

def isoExtAsSmallSetClosedType :
    DiscreteU.Ty ≅ U.{1, 4}.ext asSmallSetClosedType where
  hom := Grpd.homOf isoExtAsSmallSetHom
  inv := Grpd.homOf isoExtAsSmallSetInv
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Russell universe embedding `DiscreteU ⟶ U.{1, 4}` classifying small sets and bijections. -/
def discreteUHom : UHom DiscreteU U.{1, 4} :=
  UHom.ofTyIsoExt (embed.comp GroupoidModel.uHom.{0, 4}.toHom) isoExtAsSmallSetClosedType

/-! ## `SetModel.uHomSeq` -/

def uHomSeqObjs (i : Nat) (h : i < 4) : UnstructuredUniverse Ctx.{4} :=
  match i with
  | 0 => DiscreteU
  | 1 => U.{1, 4}
  | 2 => U.{2, 4}
  | 3 => U.{3, 4}
  | _ + 4 => by omega

def uHomSeqHomSucc' (i : Nat) (h : i < 3) :
    (uHomSeqObjs i (by omega)).UHom (uHomSeqObjs (i + 1) (by omega)) :=
  match i with
  | 0 => discreteUHom
  | 1 => GroupoidModel.uHom.{1, 4}
  | 2 => GroupoidModel.uHom.{2, 4}
  | _ + 3 => by omega

/-- Hofmann–Streicher set-univalent groupoid `UHomSeq`:
level 0 classifies small sets (`Type 0`) and bijections; levels 1–3 are `GroupoidModel.U.{1..3, 4}`. -/
def uHomSeq : UHomSeq Ctx.{4} where
  length := 3
  univMax_le := by unfold SynthLean.univMax; omega
  objs := uHomSeqObjs
  homSucc' := uHomSeqHomSucc'

/-! ## Dependent-Section Bridge for `DiscreteU` -/

section DiscreteSections

/-- Build a functor `Γ ⥤ PGrpd.{0, 0}` over `AF ⋙ discreteFunctor` from a natural section `s`. -/
def secPGrpd {Γ : Type 4} [Groupoid.{4} Γ] (AF : Γ ⥤ Type 0)
    (s : ∀ x : Γ, AF.obj x)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), AF.map f (s x) = s y) :
    Γ ⥤ PGrpd.{0, 0} where
  obj x := ⟨Grpd.of (Discrete (AF.obj x)), Discrete.mk (s x)⟩
  map {x y} f := ⟨discreteFunctor.map (AF.map f), ⟨hs f⟩⟩
  map_id x := by
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · change discreteFunctor.map (AF.map (𝟙 x)) = 𝟙 _
      rw [AF.map_id, discreteFunctor.map_id]
  map_comp {x y z} f g := by
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · change discreteFunctor.map (AF.map (f ≫ g)) =
        discreteFunctor.map (AF.map f) ⋙ discreteFunctor.map (AF.map g)
      rw [AF.map_comp, discreteFunctor.map_comp]
      rfl

lemma secPGrpd_forget {Γ : Type 4} [Groupoid.{4} Γ] (AF : Γ ⥤ Type 0)
    (s : ∀ x : Γ, AF.obj x)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), AF.map f (s x) = s y) :
    secPGrpd AF s hs ⋙ PGrpd.forgetToGrpd = AF ⋙ discreteFunctor :=
  rfl

/-- Lift a natural section of `toCoreAsSmallEquiv A` to a term `Γ ⟶ DiscreteU.Tm` of type `A`. -/
def tmOfSec {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (s : ∀ x : Γ, (toCoreAsSmallEquiv A).obj x)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A).map f (s x) = s y) :
    Γ ⟶ DiscreteU.Tm :=
  let t0 : Γ ⟶ U.{0, 4}.Tm := toCoreAsSmallEquiv.symm (secPGrpd (toCoreAsSmallEquiv A) s hs)
  embed.pb.lift t0 A (by
    apply toCoreAsSmallEquiv.injective
    have h1 : toCoreAsSmallEquiv (t0 ≫ U.{0, 4}.tp) =
        toCoreAsSmallEquiv t0 ⋙ PGrpd.forgetToGrpd.{0, 0} := rfl
    have h2 : toCoreAsSmallEquiv t0 = secPGrpd (toCoreAsSmallEquiv A) s hs :=
      Equiv.apply_symm_apply _ _
    exact h1.trans (by rw [h2, secPGrpd_forget]; rfl))

@[simp]
lemma tmOfSec_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (s : ∀ x : Γ, (toCoreAsSmallEquiv A).obj x)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A).map f (s x) = s y) :
    tmOfSec A s hs ≫ DiscreteU.tp = A :=
  embed.pb.lift_snd ..

lemma tmOfSec_comp_embed {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (s : ∀ x : Γ, (toCoreAsSmallEquiv A).obj x)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A).map f (s x) = s y) :
    tmOfSec A s hs ≫ embed.mapTm = toCoreAsSmallEquiv.symm (secPGrpd (toCoreAsSmallEquiv A) s hs) :=
  embed.pb.lift_fst ..

lemma comp_tmOfSec {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    (s : ∀ x : Γ, (toCoreAsSmallEquiv A).obj x)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A).map f (s x) = s y) :
    σ ≫ tmOfSec A s hs = tmOfSec (σ ≫ A) (fun x => s (σ.obj x)) (fun f => hs (σ.map f)) := by
  apply embed.pb.hom_ext
  · rw [Category.assoc, tmOfSec_comp_embed]
    erw [tmOfSec_comp_embed]
    apply toCoreAsSmallEquiv.injective
    erw [toCoreAsSmallEquiv_apply_comp_left, Equiv.apply_symm_apply]
  · rw [Category.assoc, tmOfSec_tp]
    erw [tmOfSec_tp]

/-- Underlying `PGrpd` typing equation for a `DiscreteU` term. -/
lemma tm_forget_eq {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    {t : Γ ⟶ DiscreteU.Tm} (ht : t ≫ DiscreteU.tp = A) :
    toCoreAsSmallEquiv (t ≫ embed.mapTm) ⋙ PGrpd.forgetToGrpd =
      toCoreAsSmallEquiv A ⋙ discreteFunctor := by
  have h1 : (t ≫ embed.mapTm) ≫ U.{0, 4}.tp = A ≫ embed.mapTy := by
    rw [Category.assoc t embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc t, ht]
  exact congrArg toCoreAsSmallEquiv h1

/-- Extract the underlying dependent section of a `DiscreteU` term. -/
def secOfTm {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (t : Γ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = A) (x : Γ) :
    (toCoreAsSmallEquiv A).obj x :=
  (PGrpd.objFiber' (tm_forget_eq ht) x).as

lemma secOfTm_natural {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (t : Γ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = A)
    {x y : Γ} (f : x ⟶ y) :
    (toCoreAsSmallEquiv A).map f (secOfTm t ht x) = secOfTm t ht y :=
  (PGrpd.mapFiber' (tm_forget_eq ht) f).eq

@[simp]
lemma secOfTm_tmOfSec {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (s : ∀ x : Γ, (toCoreAsSmallEquiv A).obj x)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A).map f (s x) = s y)
    (x : Γ) :
    secOfTm (tmOfSec A s hs) (tmOfSec_tp A s hs) x = s x := by
  unfold secOfTm
  have hF : toCoreAsSmallEquiv (tmOfSec A s hs ≫ embed.mapTm) =
      secPGrpd (toCoreAsSmallEquiv A) s hs :=
    (congrArg toCoreAsSmallEquiv (tmOfSec_comp_embed A s hs)).trans (Equiv.apply_symm_apply _ _)
  have hfib : PGrpd.objFiber' (tm_forget_eq (tmOfSec_tp A s hs)) x = Discrete.mk (s x) := by
    have aux : ∀ (G : (Γ : Type 4) ⥤ PGrpd.{0, 0}) (hG : G = secPGrpd (toCoreAsSmallEquiv A) s hs)
        (hfg : G ⋙ PGrpd.forgetToGrpd = toCoreAsSmallEquiv A ⋙ discreteFunctor),
        PGrpd.objFiber' hfg x = Discrete.mk (s x) := by
      rintro _ rfl hfg; rfl
    exact aux _ hF _
  exact congrArg Discrete.as hfib

lemma tmOfSec_secOfTm {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (t : Γ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = A) :
    tmOfSec A (secOfTm t ht) (secOfTm_natural t ht) = t := by
  apply embed.pb.hom_ext
  · rw [tmOfSec_comp_embed]
    apply toCoreAsSmallEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hfg := tm_forget_eq ht
    set F := toCoreAsSmallEquiv (t ≫ embed.mapTm)
    have hobj : ∀ z, (secPGrpd (toCoreAsSmallEquiv A) (secOfTm t ht) (secOfTm_natural t ht)).obj z = F.obj z := by
      intro z
      refine Functor.Grothendieck.ext (CategoryTheory.Functor.congr_obj hfg z).symm ?_
      change (eqToHom (CategoryTheory.Functor.congr_obj hfg z).symm).obj
          (Discrete.mk (PGrpd.objFiber' hfg z).as) = (F.obj z).fiber
      have haux : ∀ (B : Grpd.{0, 0}) (b : B) (h : B = Grpd.of (Discrete ((toCoreAsSmallEquiv A).obj z))),
          (eqToHom h.symm).obj (Discrete.mk ((eqToHom h).obj b).as) = b := by
        rintro _ b rfl; cases b; rfl
      exact haux (F.obj z).base (F.obj z).fiber (CategoryTheory.Functor.congr_obj hfg z)
    refine CategoryTheory.Functor.ext hobj (fun x y f => ?_)
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · have hmap := CategoryTheory.Functor.congr_hom hfg f
      have hb : ∀ {p q : PGrpd.{0, 0}} (hpq : p = q),
          (eqToHom hpq).base = eqToHom (congrArg Functor.Grothendieck.base hpq) := by
        rintro _ _ rfl; rfl
      change discreteFunctor.map ((toCoreAsSmallEquiv A).map f) =
        (eqToHom (hobj x)).base ≫ (F.map f).base ≫ (eqToHom (hobj y).symm).base
      rw [hb (hobj x), hb (hobj y).symm]
      change discreteFunctor.map ((toCoreAsSmallEquiv A).map f) =
        eqToHom (CategoryTheory.Functor.congr_obj hfg x).symm ⋙ (F ⋙ PGrpd.forgetToGrpd).map f ⋙
        eqToHom (CategoryTheory.Functor.congr_obj hfg y)
      rw [hmap]
      simp only [← Grpd.comp_eq_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
  · rw [tmOfSec_tp, ht]

lemma tmOfSec_eq_of_sec_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {s₁ s₂ : ∀ x : Γ, (toCoreAsSmallEquiv A).obj x}
    (h₁ : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A).map f (s₁ x) = s₁ y)
    (h₂ : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A).map f (s₂ x) = s₂ y)
    (heq : ∀ x, s₁ x = s₂ x) :
    tmOfSec A s₁ h₁ = tmOfSec A s₂ h₂ := by
  have hs : s₁ = s₂ := funext heq
  subst hs
  rfl

lemma tmOfSec_eq_of_ty_eq {Γ : Ctx.{4}} {A₁ A₂ : Γ ⟶ DiscreteU.Ty} (hA : A₁ = A₂)
    {s₁ : ∀ x : Γ, (toCoreAsSmallEquiv A₁).obj x}
    {s₂ : ∀ x : Γ, (toCoreAsSmallEquiv A₂).obj x}
    (h₁ : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A₁).map f (s₁ x) = s₁ y)
    (h₂ : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv A₂).map f (s₂ x) = s₂ y)
    (hs : ∀ x, HEq (s₁ x) (s₂ x)) :
    tmOfSec A₁ s₁ h₁ = tmOfSec A₂ s₂ h₂ := by
  subst hA
  exact tmOfSec_eq_of_sec_eq A₁ h₁ h₂ (fun x => eq_of_heq (hs x))

lemma DiscreteU_sec_obj {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (a : Γ ⟶ DiscreteU.Tm) (ha : a ≫ DiscreteU.tp = A) (x : Γ) :
    (DiscreteU.sec A a ha).obj x = ⟨x, Discrete.mk (secOfTm a ha x)⟩ := by
  rw [DiscreteU_sec_eq]
  erw [U.sec_eq]
  refine Functor.Grothendieck.ext rfl ?_
  change ((toCoreAsSmallEquiv (A ≫ embed.mapTy)).map (𝟙 x)).obj (PGrpd.objFiber' _ x) =
    Discrete.mk (PGrpd.objFiber' (tm_forget_eq ha) x).as
  erw [CategoryTheory.Functor.map_id]
  rfl

lemma secOfTm_comp {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) {A : Γ ⟶ DiscreteU.Ty}
    (t : Γ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = A) (x : Δ) :
    secOfTm (A := σ ≫ A) (σ ≫ t) (by rw [Category.assoc, ht]) x = secOfTm t ht (σ.obj x) :=
  rfl

end DiscreteSections

/-! ## Monomorphic `Pi` on `DiscreteU` and `PiSeq SetModel.uHomSeq` -/

section DiscretePi

/-- Helper morphism in `∫(toCoreAsSmallEquiv (A ≫ embed.mapTy))` lifting `f : x ⟶ y` in `Γ`. -/
def discreteExtHom {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {x y : Γ} (f : x ⟶ y) (b : (toCoreAsSmallEquiv A).obj y) :
    (⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (inv f) b)⟩ : DiscreteU.ext A) ⟶
      (⟨y, Discrete.mk b⟩ : DiscreteU.ext A) :=
  homMk f ⟨by
    change ((toCoreAsSmallEquiv A).map (inv f) ≫ (toCoreAsSmallEquiv A).map f) b = b
    rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl⟩

/-- Dependent product functor `Γ ⥤ Type 0` for `DiscreteU`. -/
def discretePiFunctor {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) : Γ ⥤ Type 0 where
  obj x := ∀ a : (toCoreAsSmallEquiv A).obj x,
    (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩
  map {x y} f := TypeCat.ofHom fun g b =>
    (toCoreAsSmallEquiv B).map (discreteExtHom A f b)
      (g ((toCoreAsSmallEquiv A).map (inv f) b))
  map_id x := by
    ext g b
    have h1 : (toCoreAsSmallEquiv A).map (inv (𝟙 x)) b = b := by
      simp [CategoryTheory.Functor.map_id]
    have hobj : (⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (inv (𝟙 x)) b)⟩ : DiscreteU.ext A) =
        ⟨x, Discrete.mk b⟩ := by rw [h1]
    have hhom : discreteExtHom A (𝟙 x) b = eqToHom hobj := by
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
      · exact (grothendieck_eqToHom_base hobj).symm
    change (toCoreAsSmallEquiv B).map (discreteExtHom A (𝟙 x) b)
        (g ((toCoreAsSmallEquiv A).map (inv (𝟙 x)) b)) = g b
    rw [hhom]
    have aux : ∀ (b' : (toCoreAsSmallEquiv A).obj x) (hb' : b' = b)
        (ho : (⟨x, Discrete.mk b'⟩ : DiscreteU.ext A) = ⟨x, Discrete.mk b⟩),
        (toCoreAsSmallEquiv B).map (eqToHom ho) (g b') = g b := by
      rintro _ rfl ho
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact aux _ h1 hobj
  map_comp {x y z} f₁ f₂ := by
    ext g c
    have hinv : (toCoreAsSmallEquiv A).map (inv (f₁ ≫ f₂)) c =
        (toCoreAsSmallEquiv A).map (inv f₁) ((toCoreAsSmallEquiv A).map (inv f₂) c) := by
      rw [IsIso.inv_comp, CategoryTheory.Functor.map_comp]; rfl
    have hobj : (⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (inv (f₁ ≫ f₂)) c)⟩ : DiscreteU.ext A) =
        ⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (inv f₁) ((toCoreAsSmallEquiv A).map (inv f₂) c))⟩ := by
      rw [hinv]
    have hhom : discreteExtHom A (f₁ ≫ f₂) c =
        eqToHom hobj ≫
          discreteExtHom A f₁ ((toCoreAsSmallEquiv A).map (inv f₂) c) ≫
          discreteExtHom A f₂ c := by
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
      · change f₁ ≫ f₂ = (eqToHom hobj).base ≫ f₁ ≫ f₂
        rw [grothendieck_eqToHom_base hobj, Category.id_comp]
    change (toCoreAsSmallEquiv B).map (discreteExtHom A (f₁ ≫ f₂) c)
        (g ((toCoreAsSmallEquiv A).map (inv (f₁ ≫ f₂)) c)) =
      (toCoreAsSmallEquiv B).map (discreteExtHom A f₂ c)
        ((toCoreAsSmallEquiv B).map (discreteExtHom A f₁ ((toCoreAsSmallEquiv A).map (inv f₂) c))
          (g ((toCoreAsSmallEquiv A).map (inv f₁) ((toCoreAsSmallEquiv A).map (inv f₂) c))))
    rw [hhom]
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have aux : ∀ (c' : (toCoreAsSmallEquiv A).obj x)
        (hc' : c' = (toCoreAsSmallEquiv A).map (inv f₁) ((toCoreAsSmallEquiv A).map (inv f₂) c))
        (ho : (⟨x, Discrete.mk c'⟩ : DiscreteU.ext A) =
          ⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (inv f₁) ((toCoreAsSmallEquiv A).map (inv f₂) c))⟩),
        (toCoreAsSmallEquiv B).map (discreteExtHom A f₂ c)
          ((toCoreAsSmallEquiv B).map (discreteExtHom A f₁ ((toCoreAsSmallEquiv A).map (inv f₂) c))
            ((toCoreAsSmallEquiv B).map (eqToHom ho) (g c'))) =
        (toCoreAsSmallEquiv B).map (discreteExtHom A f₂ c)
          ((toCoreAsSmallEquiv B).map (discreteExtHom A f₁ ((toCoreAsSmallEquiv A).map (inv f₂) c))
            (g ((toCoreAsSmallEquiv A).map (inv f₁) ((toCoreAsSmallEquiv A).map (inv f₂) c)))) := by
      rintro _ rfl ho
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact aux _ hinv hobj

def discretePi {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm (discretePiFunctor B)

lemma discretePi_comp {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    {σA : Δ ⟶ DiscreteU.Ty} (eq : σ ≫ A = σA) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    discretePi (DiscreteU.substWk σ A σA eq ≫ B) = σ ≫ discretePi B := by
  subst eq
  apply toCoreAsSmallEquiv.injective
  erw [toCoreAsSmallEquiv_apply_comp_left, discretePi, discretePi,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hwk := DiscreteU_substWk_eq_pre σ A
  have hobj : ∀ x, (discretePiFunctor (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).obj x =
      (σ ⋙ discretePiFunctor B).obj x := by
    intro x
    change (∀ a : (toCoreAsSmallEquiv A).obj (σ.obj x),
        (toCoreAsSmallEquiv B).obj ((DiscreteU.substWk σ A (σ ≫ A) rfl).obj ⟨x, Discrete.mk a⟩)) =
      (∀ a : (toCoreAsSmallEquiv A).obj (σ.obj x),
        (toCoreAsSmallEquiv B).obj ⟨σ.obj x, Discrete.mk a⟩)
    rw [hwk]
    rfl
  refine CategoryTheory.Functor.ext hobj (fun x y f => ?_)
  ext g
  funext b
  have hinv : σ.map (inv f) = inv (σ.map f) := CategoryTheory.Functor.map_inv σ f
  have hpt : (pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ).obj
      ⟨x, Discrete.mk ((toCoreAsSmallEquiv (σ ≫ A)).map (inv f) b)⟩ =
      ⟨σ.obj x, Discrete.mk ((toCoreAsSmallEquiv A).map (inv (σ.map f)) b)⟩ := by
    change (⟨σ.obj x, Discrete.mk ((toCoreAsSmallEquiv (σ ≫ A)).map (inv f) b)⟩ : DiscreteU.ext A) = _
    exact congrArg (fun a => (⟨σ.obj x, Discrete.mk a⟩ : DiscreteU.ext A))
      (by change (toCoreAsSmallEquiv A).map (σ.map (inv f)) b = _; rw [hinv])
  have hmap : (pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ).map (discreteExtHom (σ ≫ A) f b) =
      eqToHom hpt ≫ discreteExtHom A (σ.map f) b := by
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · change σ.map f = (eqToHom hpt).base ≫ σ.map f
      exact (Category.id_comp _).symm.trans (congrArg (· ≫ σ.map f) (grothendieck_eqToHom_base hpt).symm)
  have aux : ∀ (w : DiscreteU.ext (σ ≫ A) ⟶ DiscreteU.ext A)
      (hw : w = pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ)
      (g : ∀ a : (toCoreAsSmallEquiv A).obj (σ.obj x), (toCoreAsSmallEquiv B).obj (w.obj ⟨x, Discrete.mk a⟩))
      (he : (∀ a : (toCoreAsSmallEquiv A).obj (σ.obj x), (toCoreAsSmallEquiv B).obj (w.obj ⟨x, Discrete.mk a⟩)) =
            (∀ a : (toCoreAsSmallEquiv A).obj (σ.obj x), (toCoreAsSmallEquiv B).obj ⟨σ.obj x, Discrete.mk a⟩))
      (he' : (∀ a : (toCoreAsSmallEquiv A).obj (σ.obj y), (toCoreAsSmallEquiv B).obj (w.obj ⟨y, Discrete.mk a⟩)) =
             (∀ a : (toCoreAsSmallEquiv A).obj (σ.obj y), (toCoreAsSmallEquiv B).obj ⟨σ.obj y, Discrete.mk a⟩)),
      (toCoreAsSmallEquiv B).map (w.map (discreteExtHom (σ ≫ A) f b))
        (g ((toCoreAsSmallEquiv A).map (σ.map (inv f)) b)) =
      ((eqToHom he'.symm : _ ⟶ _) (fun b' =>
        (toCoreAsSmallEquiv B).map (discreteExtHom A (σ.map f) b')
          (((eqToHom he : _ ⟶ _) g) ((toCoreAsSmallEquiv A).map (inv (σ.map f)) b')))) b := by
    rintro _ rfl g he he'
    change (toCoreAsSmallEquiv B).map ((pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ).map (discreteExtHom (σ ≫ A) f b))
        (g ((toCoreAsSmallEquiv A).map (σ.map (inv f)) b)) =
      (toCoreAsSmallEquiv B).map (discreteExtHom A (σ.map f) b)
        (g ((toCoreAsSmallEquiv A).map (inv (σ.map f)) b))
    rw [hmap]
    erw [CategoryTheory.Functor.map_comp]
    have aux2 : ∀ (k : σ.obj y ⟶ σ.obj x) (hk : k = inv (σ.map f))
        (ho : (⟨σ.obj x, Discrete.mk ((toCoreAsSmallEquiv A).map k b)⟩ : DiscreteU.ext A) =
          ⟨σ.obj x, Discrete.mk ((toCoreAsSmallEquiv A).map (inv (σ.map f)) b)⟩),
        (toCoreAsSmallEquiv B).map (discreteExtHom A (σ.map f) b)
          ((toCoreAsSmallEquiv B).map (eqToHom ho) (g ((toCoreAsSmallEquiv A).map k b))) =
        (toCoreAsSmallEquiv B).map (discreteExtHom A (σ.map f) b)
          (g ((toCoreAsSmallEquiv A).map (inv (σ.map f)) b)) := by
      rintro _ rfl ho
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact aux2 _ hinv _
  exact aux _ hwk g (hobj x) (hobj y)

/-- Unpack a section of `discretePi B` at `x` into a dependent function. -/
def piSecOfTm {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (f : Γ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discretePi B) (x : Γ) :
    ∀ a : (toCoreAsSmallEquiv A).obj x, (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩ :=
  (eqToHom (by rw [discretePi, Equiv.apply_symm_apply]; rfl) :
    (toCoreAsSmallEquiv (discretePi B)).obj x ⟶ _) (secOfTm f hf x)

lemma piSecOfTm_natural {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (f : Γ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discretePi B)
    {x y : Γ} (u : x ⟶ y) (b : (toCoreAsSmallEquiv A).obj y) :
    (toCoreAsSmallEquiv B).map (discreteExtHom A u b)
      (piSecOfTm f hf x ((toCoreAsSmallEquiv A).map (inv u) b)) =
    piSecOfTm f hf y b := by
  have h := secOfTm_natural f hf u
  have heq : toCoreAsSmallEquiv (discretePi B) = discretePiFunctor B :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv (discretePiFunctor B)
  have hmap := CategoryTheory.Functor.congr_hom heq u
  have h1 : (discretePiFunctor B).map u (piSecOfTm f hf x) = piSecOfTm f hf y := by
    change (discretePiFunctor B).map u ((eqToHom (CategoryTheory.Functor.congr_obj heq x)) (secOfTm f hf x)) =
      (eqToHom (CategoryTheory.Functor.congr_obj heq y)) (secOfTm f hf y)
    rw [← h]
    change (eqToHom (CategoryTheory.Functor.congr_obj heq x) ≫ (discretePiFunctor B).map u) (secOfTm f hf x) =
      ((toCoreAsSmallEquiv (discretePi B)).map u ≫ eqToHom (CategoryTheory.Functor.congr_obj heq y)) (secOfTm f hf x)
    rw [hmap, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact congrFun h1 b

/-- `PolymorphicPi DiscreteU DiscreteU DiscreteU` via set-theoretic dependent functions. -/
def discreteMonomorphicPi : DiscreteU.PolymorphicPi DiscreteU DiscreteU where
  Pi := discretePi
  Pi_comp := discretePi_comp
  lam B b b_tp :=
    tmOfSec (discretePi B)
      (fun x a => secOfTm b b_tp ⟨x, Discrete.mk a⟩)
      (fun {x y} f => by
        funext a
        exact secOfTm_natural b b_tp (discreteExtHom _ f a))
  lam_comp {Γ Δ} σ A σA eq B b b_tp := by
    subst eq
    have hcomp := comp_tmOfSec σ (discretePi B)
      (fun x a => secOfTm b b_tp ⟨x, Discrete.mk a⟩)
      (fun {x y} f => by funext a; exact secOfTm_natural b b_tp (discreteExtHom _ f a))
    refine Eq.trans ?_ hcomp.symm
    have hwk := DiscreteU_substWk_eq_pre σ A
    refine tmOfSec_eq_of_ty_eq (discretePi_comp σ A rfl B) _ _ (fun x => ?_)
    apply Function.hfunext rfl
    intro a₁ a₂ ha
    cases eq_of_heq ha
    have h := secOfTm_comp (DiscreteU.substWk σ A (σ ≫ A) rfl) b b_tp ⟨x, Discrete.mk a₁⟩
    rw [h]
    have hpt : (DiscreteU.substWk σ A (σ ≫ A) rfl).obj ⟨x, Discrete.mk a₁⟩ = ⟨σ.obj x, Discrete.mk a₁⟩ := by
      rw [hwk]; rfl
    have haux : ∀ (p q : DiscreteU.ext A) (hpq : p = q), HEq (secOfTm b b_tp p) (secOfTm b b_tp q) := by
      rintro _ _ rfl; rfl
    exact haux _ _ hpt
  lam_tp B b b_tp := tmOfSec_tp ..
  unLam {Γ A} B f f_tp :=
    tmOfSec B
      (fun p => piSecOfTm f f_tp p.base p.fiber.as)
      (fun {p q} u => by
        rcases p with ⟨pb, ⟨pa⟩⟩
        have hfib : (toCoreAsSmallEquiv A).map u.base pa = q.fiber.as := u.fiber.eq
        have hinv : (toCoreAsSmallEquiv A).map (inv u.base) q.fiber.as = pa := by
          rw [← hfib]
          change ((toCoreAsSmallEquiv A).map u.base ≫ (toCoreAsSmallEquiv A).map (inv u.base)) pa = _
          rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl
        have hpeq : (⟨pb, Discrete.mk pa⟩ : DiscreteU.ext A) =
            ⟨pb, Discrete.mk ((toCoreAsSmallEquiv A).map (inv u.base) q.fiber.as)⟩ :=
          congrArg (fun a => (⟨pb, Discrete.mk a⟩ : DiscreteU.ext A)) hinv.symm
        have hu : u = eqToHom hpeq ≫ discreteExtHom A u.base q.fiber.as := by
          apply Functor.Grothendieck.Hom.ext
          · exact (fun (v w : Discrete.Hom _ _) => by cases v; cases w; rfl) _ _
          · change u.base = (eqToHom hpeq).base ≫ u.base
            exact (Category.id_comp _).symm.trans (congrArg (· ≫ u.base) (grothendieck_eqToHom_base hpeq).symm)
        have hval := piSecOfTm_natural f f_tp u.base q.fiber.as
        rw [← hval]
        conv_lhs => rw [hu]
        erw [CategoryTheory.Functor.map_comp]
        have aux : ∀ (a' : (toCoreAsSmallEquiv A).obj pb) (ha' : a' = pa)
            (ho : (⟨pb, Discrete.mk pa⟩ : DiscreteU.ext A) = ⟨pb, Discrete.mk a'⟩),
            (toCoreAsSmallEquiv B).map (eqToHom ho) (piSecOfTm f f_tp pb pa) =
            piSecOfTm f f_tp pb a' := by
          rintro _ rfl ho
          erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
        exact congrArg ((toCoreAsSmallEquiv B).map (discreteExtHom A u.base q.fiber.as)) (aux _ hinv hpeq))
  unLam_tp B f f_tp := tmOfSec_tp ..
  unLam_lam B b b_tp := by
    refine Eq.trans ?_ (tmOfSec_secOfTm b b_tp)
    apply tmOfSec_eq_of_sec_eq
    intro ⟨x, ⟨a⟩⟩
    change piSecOfTm (tmOfSec (discretePi B) _ _) (tmOfSec_tp ..) x a = secOfTm b b_tp ⟨x, Discrete.mk a⟩
    dsimp only [piSecOfTm]
    erw [secOfTm_tmOfSec]
    erw [eqToHom_refl]
    rfl
  lam_unLam B f f_tp := by
    refine Eq.trans ?_ (tmOfSec_secOfTm f f_tp)
    apply tmOfSec_eq_of_sec_eq
    intro x
    funext a
    erw [secOfTm_tmOfSec]
    dsimp only [piSecOfTm]
    erw [eqToHom_refl]
    rfl

def uHomSeqMonomorphicPi (i : Nat) (ilen : i < 4) :
    uHomSeq[i].PolymorphicPi uHomSeq[i] uHomSeq[i] :=
  match i with
  | 0 => discreteMonomorphicPi
  | 1 => UMonomorphicPi.{1, 4}
  | 2 => UMonomorphicPi.{2, 4}
  | 3 => UMonomorphicPi.{3, 4}
  | _ + 4 => by omega

instance : uHomSeq.PiSeq where
  polyPi
  | 0, 0, _, _ => discreteMonomorphicPi
  | i, j, ilen, jlen => .ofMonomorphic (uHomSeqMonomorphicPi (max i j) (Nat.max_lt.mpr ⟨ilen, jlen⟩))
      (uHomSeq.homOfLe i (max i j)) (uHomSeq.homOfLe j (max i j))

end DiscretePi

/-! ## `SigSeq SetModel.uHomSeq` -/

section DiscreteSigma

/-- Forward lifting morphism in `DiscreteU.ext A` over `f : x ⟶ y`. -/
def discreteExtHomFwd {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {x y : Γ} (f : x ⟶ y) (a : (toCoreAsSmallEquiv A).obj x) :
    (⟨x, Discrete.mk a⟩ : DiscreteU.ext A) ⟶
      (⟨y, Discrete.mk ((toCoreAsSmallEquiv A).map f a)⟩ : DiscreteU.ext A) :=
  homMk f (𝟙 _)

/-- Dependent sum functor `Γ ⥤ Type 0` for `DiscreteU`. -/
def discreteSigFunctor {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) : Γ ⥤ Type 0 where
  obj x := Σ a : (toCoreAsSmallEquiv A).obj x,
    (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩
  map {x y} f := TypeCat.ofHom fun p =>
    ⟨(toCoreAsSmallEquiv A).map f p.1,
     (toCoreAsSmallEquiv B).map (discreteExtHomFwd A f p.1) p.2⟩
  map_id x := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_
    have ha : (toCoreAsSmallEquiv A).map (𝟙 x) a = a := by simp
    have hobj : (⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (𝟙 x) a)⟩ : DiscreteU.ext A) =
        ⟨x, Discrete.mk a⟩ := by rw [ha]
    have hhom : discreteExtHomFwd A (𝟙 x) a = eqToHom hobj.symm := by
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
      · exact (grothendieck_eqToHom_base hobj.symm).symm
    change (⟨(toCoreAsSmallEquiv A).map (𝟙 x) a, _⟩ :
        Σ a' : (toCoreAsSmallEquiv A).obj x, (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a'⟩) = ⟨a, b⟩
    refine Sigma.ext ha ?_
    change HEq ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A (𝟙 x) a) b) b
    rw [hhom]
    have aux : ∀ (a' : (toCoreAsSmallEquiv A).obj x) (ha' : a' = a)
        (ho : (⟨x, Discrete.mk a'⟩ : DiscreteU.ext A) = ⟨x, Discrete.mk a⟩),
        HEq ((toCoreAsSmallEquiv B).map (eqToHom ho.symm) b) b := by
      rintro _ rfl ho
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact aux _ ha hobj
  map_comp {x y z} f₁ f₂ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_
    have ha : (toCoreAsSmallEquiv A).map (f₁ ≫ f₂) a =
        (toCoreAsSmallEquiv A).map f₂ ((toCoreAsSmallEquiv A).map f₁ a) := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hobj : (⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map f₂ ((toCoreAsSmallEquiv A).map f₁ a))⟩ : DiscreteU.ext A) =
        ⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map (f₁ ≫ f₂) a)⟩ := by rw [ha]
    have hhom : discreteExtHomFwd A (f₁ ≫ f₂) a =
        discreteExtHomFwd A f₁ a ≫
        discreteExtHomFwd A f₂ ((toCoreAsSmallEquiv A).map f₁ a) ≫
        eqToHom hobj := by
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
      · change f₁ ≫ f₂ = f₁ ≫ f₂ ≫ (eqToHom hobj).base
        rw [grothendieck_eqToHom_base hobj, Category.comp_id]
    change (⟨(toCoreAsSmallEquiv A).map (f₁ ≫ f₂) a, _⟩ :
        Σ a' : (toCoreAsSmallEquiv A).obj z, (toCoreAsSmallEquiv B).obj ⟨z, Discrete.mk a'⟩) =
      ⟨(toCoreAsSmallEquiv A).map f₂ ((toCoreAsSmallEquiv A).map f₁ a), _⟩
    refine Sigma.ext ha ?_
    change HEq ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A (f₁ ≫ f₂) a) b)
      ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₂ ((toCoreAsSmallEquiv A).map f₁ a))
        ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₁ a) b))
    have hstep : (toCoreAsSmallEquiv B).map (discreteExtHomFwd A (f₁ ≫ f₂) a) b =
        (toCoreAsSmallEquiv B).map (eqToHom hobj)
          ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₂ ((toCoreAsSmallEquiv A).map f₁ a))
            ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₁ a) b)) := by
      refine (congrArg (fun u => (toCoreAsSmallEquiv B).map u b) hhom).trans ?_
      erw [(toCoreAsSmallEquiv B).map_comp, (toCoreAsSmallEquiv B).map_comp]
      rfl
    rw [hstep]
    have aux : ∀ (a' : (toCoreAsSmallEquiv A).obj z)
        (ha' : a' = (toCoreAsSmallEquiv A).map f₂ ((toCoreAsSmallEquiv A).map f₁ a))
        (ho : (⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map f₂ ((toCoreAsSmallEquiv A).map f₁ a))⟩ : DiscreteU.ext A) =
          ⟨z, Discrete.mk a'⟩),
        HEq ((toCoreAsSmallEquiv B).map (eqToHom ho)
          ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₂ ((toCoreAsSmallEquiv A).map f₁ a))
            ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₁ a) b)))
          ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₂ ((toCoreAsSmallEquiv A).map f₁ a))
            ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f₁ a) b)) := by
      rintro _ rfl ho
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact aux _ ha hobj

def discreteSig {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm (discreteSigFunctor B)

lemma discreteSig_comp {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    {σA : Δ ⟶ DiscreteU.Ty} (eq : σ ≫ A = σA) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    discreteSig (DiscreteU.substWk σ A σA eq ≫ B) = σ ≫ discreteSig B := by
  subst eq
  apply toCoreAsSmallEquiv.injective
  erw [toCoreAsSmallEquiv_apply_comp_left, discreteSig, discreteSig,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hwk := DiscreteU_substWk_eq_pre σ A
  have hobj : ∀ x, (discreteSigFunctor (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).obj x =
      (σ ⋙ discreteSigFunctor B).obj x := by
    intro x
    change (Σ a : (toCoreAsSmallEquiv A).obj (σ.obj x),
        (toCoreAsSmallEquiv B).obj ((DiscreteU.substWk σ A (σ ≫ A) rfl).obj ⟨x, Discrete.mk a⟩)) =
      (Σ a : (toCoreAsSmallEquiv A).obj (σ.obj x),
        (toCoreAsSmallEquiv B).obj ⟨σ.obj x, Discrete.mk a⟩)
    rw [hwk]
    rfl
  refine CategoryTheory.Functor.ext hobj (fun x y f => ?_)
  refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_
  have aux : ∀ (w : DiscreteU.ext (σ ≫ A) ⟶ DiscreteU.ext A)
      (hw : w = pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ)
      (p : Σ a : (toCoreAsSmallEquiv A).obj (σ.obj x), (toCoreAsSmallEquiv B).obj (w.obj ⟨x, Discrete.mk a⟩))
      (he : (Σ a : (toCoreAsSmallEquiv A).obj (σ.obj x), (toCoreAsSmallEquiv B).obj (w.obj ⟨x, Discrete.mk a⟩)) =
            (Σ a : (toCoreAsSmallEquiv A).obj (σ.obj x), (toCoreAsSmallEquiv B).obj ⟨σ.obj x, Discrete.mk a⟩))
      (he' : (Σ a : (toCoreAsSmallEquiv A).obj (σ.obj y), (toCoreAsSmallEquiv B).obj (w.obj ⟨y, Discrete.mk a⟩)) =
             (Σ a : (toCoreAsSmallEquiv A).obj (σ.obj y), (toCoreAsSmallEquiv B).obj ⟨σ.obj y, Discrete.mk a⟩)),
      (⟨(toCoreAsSmallEquiv A).map (σ.map f) p.1,
          (toCoreAsSmallEquiv B).map (w.map (discreteExtHomFwd (σ ≫ A) f p.1)) p.2⟩ :
        Σ a : (toCoreAsSmallEquiv A).obj (σ.obj y), (toCoreAsSmallEquiv B).obj (w.obj ⟨y, Discrete.mk a⟩)) =
      (eqToHom he'.symm : _ ⟶ _)
        ⟨(toCoreAsSmallEquiv A).map (σ.map f) ((eqToHom he : _ ⟶ _) p).1,
          (toCoreAsSmallEquiv B).map (discreteExtHomFwd A (σ.map f) ((eqToHom he : _ ⟶ _) p).1)
            ((eqToHom he : _ ⟶ _) p).2⟩ := by
    rintro _ rfl ⟨a, b⟩ he he'
    rfl
  exact aux _ hwk ⟨a, b⟩ (hobj x) (hobj y)

/-- Unpack a section of `discreteSig B` at `x` into a Sigma pair. -/
def sigSecOfTm {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (s : Γ ⟶ DiscreteU.Tm) (hs : s ≫ DiscreteU.tp = discreteSig B) (x : Γ) :
    Σ a : (toCoreAsSmallEquiv A).obj x, (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩ :=
  (eqToHom (by rw [discreteSig, Equiv.apply_symm_apply]; rfl) :
    (toCoreAsSmallEquiv (discreteSig B)).obj x ⟶ _) (secOfTm s hs x)

/-- Pack a Sigma pair into `(toCoreAsSmallEquiv (discreteSig B)).obj x`. -/
def sigValMk {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (x : Γ) (p : Σ a : (toCoreAsSmallEquiv A).obj x, (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩) :
    (toCoreAsSmallEquiv (discreteSig B)).obj x :=
  (eqToHom (by rw [discreteSig, Equiv.apply_symm_apply]; rfl) :
    (Σ a : (toCoreAsSmallEquiv A).obj x, (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩) ⟶ _) p

lemma sigSecOfTm_natural {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (s : Γ ⟶ DiscreteU.Tm) (hs : s ≫ DiscreteU.tp = discreteSig B)
    {x y : Γ} (f : x ⟶ y) :
    (⟨(toCoreAsSmallEquiv A).map f (sigSecOfTm s hs x).1,
      (toCoreAsSmallEquiv B).map (discreteExtHomFwd A f (sigSecOfTm s hs x).1) (sigSecOfTm s hs x).2⟩ :
      Σ a : (toCoreAsSmallEquiv A).obj y, (toCoreAsSmallEquiv B).obj ⟨y, Discrete.mk a⟩) =
    sigSecOfTm s hs y := by
  have h := secOfTm_natural s hs f
  have heq : toCoreAsSmallEquiv (discreteSig B) = discreteSigFunctor B :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv (discreteSigFunctor B)
  have hmap := CategoryTheory.Functor.congr_hom heq f
  change (discreteSigFunctor B).map f ((eqToHom (CategoryTheory.Functor.congr_obj heq x)) (secOfTm s hs x)) =
    (eqToHom (CategoryTheory.Functor.congr_obj heq y)) (secOfTm s hs y)
  rw [← h]
  change (eqToHom (CategoryTheory.Functor.congr_obj heq x) ≫ (discreteSigFunctor B).map f) (secOfTm s hs x) =
    ((toCoreAsSmallEquiv (discreteSig B)).map f ≫ eqToHom (CategoryTheory.Functor.congr_obj heq y)) (secOfTm s hs x)
  rw [hmap, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

lemma sigValMk_natural {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    {x y : Γ} (f : x ⟶ y) (p : Σ a : (toCoreAsSmallEquiv A).obj x, (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩) :
    (toCoreAsSmallEquiv (discreteSig B)).map f (sigValMk x p) =
      sigValMk y ⟨(toCoreAsSmallEquiv A).map f p.1,
        (toCoreAsSmallEquiv B).map (discreteExtHomFwd A f p.1) p.2⟩ := by
  have heq : toCoreAsSmallEquiv (discreteSig B) = discreteSigFunctor B :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv (discreteSigFunctor B)
  have hmap := CategoryTheory.Functor.congr_hom heq f
  change ((eqToHom (CategoryTheory.Functor.congr_obj heq x).symm) ≫ (toCoreAsSmallEquiv (discreteSig B)).map f) p =
    ((discreteSigFunctor B).map f ≫ eqToHom (CategoryTheory.Functor.congr_obj heq y).symm) p
  rw [hmap, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

lemma typeCat_eqToHom_trans {X Y Z : Type 0} (h1 : X = Y) (h2 : Y = Z) (x : X) :
    (eqToHom h2 : Y ⟶ Z) ((eqToHom h1 : X ⟶ Y) x) = (eqToHom (h1.trans h2) : X ⟶ Z) x := by
  subst h1; subst h2; rfl

lemma typeCat_eqToHom_refl {X : Type 0} (h : X = X) (x : X) :
    (eqToHom h : X ⟶ X) x = x := by
  rw [eqToHom_refl]; rfl

lemma sigValMk_sigSecOfTm {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (s : Γ ⟶ DiscreteU.Tm) (hs : s ≫ DiscreteU.tp = discreteSig B) (x : Γ) :
    sigValMk x (sigSecOfTm s hs x) = secOfTm s hs x := by
  dsimp only [sigValMk, sigSecOfTm]
  rw [typeCat_eqToHom_trans, typeCat_eqToHom_refl]

lemma sigSecOfTm_sigValMk {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (s : ∀ x : Γ, Σ a : (toCoreAsSmallEquiv A).obj x, (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩)
    (hs : ∀ {x y : Γ} (f : x ⟶ y), (toCoreAsSmallEquiv (discreteSig B)).map f (sigValMk x (s x)) = sigValMk y (s y))
    (x : Γ) :
    sigSecOfTm (tmOfSec (discreteSig B) (fun z => sigValMk z (s z)) hs) (tmOfSec_tp ..) x = s x := by
  dsimp only [sigSecOfTm]
  erw [secOfTm_tmOfSec]
  dsimp only [sigValMk]
  rw [typeCat_eqToHom_trans, typeCat_eqToHom_refl]

lemma secOfTm_cast {Γ : Ctx.{4}} {A₁ A₂ : Γ ⟶ DiscreteU.Ty} (hA : A₁ = A₂)
    (t : Γ ⟶ DiscreteU.Tm) (h₁ : t ≫ DiscreteU.tp = A₁) (h₂ : t ≫ DiscreteU.tp = A₂) (x : Γ) :
    HEq (secOfTm t h₁ x) (secOfTm t h₂ x) := by
  subst hA; rfl

lemma DiscreteU_sec_map {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (a : Γ ⟶ DiscreteU.Tm) (ha : a ≫ DiscreteU.tp = A)
    {x y : Γ} (f : x ⟶ y) {ax : (toCoreAsSmallEquiv A).obj x} {ay : (toCoreAsSmallEquiv A).obj y}
    (hx : (DiscreteU.sec A a ha).obj x = ⟨x, Discrete.mk ax⟩)
    (hy : (DiscreteU.sec A a ha).obj y = ⟨y, Discrete.mk ay⟩)
    (hfa : (toCoreAsSmallEquiv A).map f ax = ay) :
    (DiscreteU.sec A a ha).map f =
      eqToHom hx ≫ discreteExtHomFwd A f ax ≫
        eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) hfa) ≫ eqToHom hy.symm := by
  apply Functor.Grothendieck.Hom.ext
  · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
  · have hb : ∀ {p q : DiscreteU.ext A} (hpq : p = q),
        (eqToHom hpq).base = eqToHom (congrArg Functor.Grothendieck.base hpq) := by
      rintro _ _ rfl; rfl
    have hb_mid : (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) hfa)).base = 𝟙 y := by
      have aux_m : ∀ (a' : (toCoreAsSmallEquiv A).obj y) (h' : a' = ay),
          (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) h')).base = 𝟙 y := by
        rintro _ rfl; rfl
      exact aux_m _ hfa
    change ((DiscreteU.sec A a ha).map f).base =
      (eqToHom hx).base ≫ f ≫
        (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) hfa)).base ≫
        (eqToHom hy.symm).base
    rw [hb hx, hb_mid, hb hy.symm]
    erw [Category.id_comp]
    exact CategoryTheory.Functor.congr_hom (sec_disp DiscreteU A a ha) f

/-- `PolymorphicSigma DiscreteU DiscreteU DiscreteU` via dependent sections. -/
def discreteMonomorphicSig : DiscreteU.PolymorphicSigma DiscreteU DiscreteU where
  Sig := discreteSig
  Sig_comp := discreteSig_comp
  pair {Γ A} B a a_tp b b_tp :=
    tmOfSec (discreteSig B)
      (fun x => sigValMk x
        ⟨secOfTm a a_tp x,
         (eqToHom (congrArg (toCoreAsSmallEquiv B).obj (DiscreteU_sec_obj A a a_tp x))) (secOfTm b b_tp x)⟩)
      (fun {x y} f => by
        rw [sigValMk_natural]
        congr 1
        have ha : (toCoreAsSmallEquiv A).map f (secOfTm a a_tp x) = secOfTm a a_tp y :=
          secOfTm_natural a a_tp f
        have hb : (toCoreAsSmallEquiv B).map ((DiscreteU.sec A a a_tp).map f) (secOfTm b b_tp x) =
            secOfTm b b_tp y := secOfTm_natural b b_tp f
        have hsec := DiscreteU_sec_map A a a_tp f (DiscreteU_sec_obj A a a_tp x) (DiscreteU_sec_obj A a a_tp y) ha
        refine Sigma.ext ha ?_
        have hstep : secOfTm b b_tp y =
            (toCoreAsSmallEquiv B).map (eqToHom (DiscreteU_sec_obj A a a_tp y).symm)
              ((toCoreAsSmallEquiv B).map (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) ha))
                ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f (secOfTm a a_tp x))
                  ((toCoreAsSmallEquiv B).map (eqToHom (DiscreteU_sec_obj A a a_tp x)) (secOfTm b b_tp x)))) := by
          rw [← hb, hsec]
          erw [(toCoreAsSmallEquiv B).map_comp, (toCoreAsSmallEquiv B).map_comp, (toCoreAsSmallEquiv B).map_comp]
          rfl
        have hstep2 : (eqToHom (congrArg (toCoreAsSmallEquiv B).obj (DiscreteU_sec_obj A a a_tp y)))
            (secOfTm b b_tp y) =
            (toCoreAsSmallEquiv B).map (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) ha))
              ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f (secOfTm a a_tp x))
                ((eqToHom (congrArg (toCoreAsSmallEquiv B).obj (DiscreteU_sec_obj A a a_tp x)))
                  (secOfTm b b_tp x))) := by
          rw [hstep]
          have h1 : ∀ {p q : DiscreteU.ext A} (hpq : p = q) (v : (toCoreAsSmallEquiv B).obj p),
              (toCoreAsSmallEquiv B).map (eqToHom hpq) v =
                (eqToHom (congrArg (toCoreAsSmallEquiv B).obj hpq)) v := by
            rintro _ _ rfl v; rw [eqToHom_refl, (toCoreAsSmallEquiv B).map_id]; rfl
          erw [h1 (DiscreteU_sec_obj A a a_tp y).symm, h1 (DiscreteU_sec_obj A a a_tp x)]
          rw [typeCat_eqToHom_trans, typeCat_eqToHom_refl]
        change HEq _ ((eqToHom (congrArg (toCoreAsSmallEquiv B).obj (DiscreteU_sec_obj A a a_tp y))) (secOfTm b b_tp y))
        rw [hstep2]
        have aux : ∀ (a' : (toCoreAsSmallEquiv A).obj y) (ha' : a' = secOfTm a a_tp y)
            (v : (toCoreAsSmallEquiv B).obj ⟨y, Discrete.mk a'⟩),
            HEq v ((toCoreAsSmallEquiv B).map (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) ha')) v) := by
          rintro _ rfl v; erw [eqToHom_refl, (toCoreAsSmallEquiv B).map_id]; rfl
        exact aux _ ha _)
  pair_comp {Γ Δ} σ {A σA} eq B a a_tp b b_tp := by
    subst eq
    refine Eq.trans ?_ (comp_tmOfSec σ (discreteSig B) _ _).symm
    have hwk := DiscreteU_substWk_eq_pre σ A
    refine tmOfSec_eq_of_ty_eq (discreteSig_comp σ A rfl B) _ _ (fun x => ?_)
    have ha : secOfTm (σ ≫ a) (by rw [Category.assoc, a_tp]) x = secOfTm a a_tp (σ.obj x) :=
      secOfTm_comp σ a a_tp x
    have hb : HEq (secOfTm (σ ≫ b) (by rw [Category.assoc, b_tp, comp_sec_assoc (σA := σ ≫ A) (eq := rfl)]) x)
        (secOfTm b b_tp (σ.obj x)) :=
      (secOfTm_cast (comp_sec_assoc DiscreteU σ A (σ ≫ A) rfl a a_tp B).symm (σ ≫ b) _ (by rw [Category.assoc, b_tp]) x).trans
        (heq_of_eq (secOfTm_comp σ b b_tp x))
    have h1 : ∀ {X Y : Type 0} (h : X = Y) (v : X), HEq ((eqToHom h : X ⟶ Y) v) v := by
      rintro _ _ rfl v; rw [eqToHom_refl]; rfl
    refine (h1 _ _).trans ((HEq.trans ?_ (h1 _ _).symm))
    have aux : ∀ (w : DiscreteU.ext (σ ≫ A) ⟶ DiscreteU.ext A)
        (hw : w = pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ)
        (p1 : (toCoreAsSmallEquiv (w ≫ B)).obj ⟨x, Discrete.mk (secOfTm (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc, a_tp]) x)⟩)
        (p2 : (toCoreAsSmallEquiv B).obj ⟨σ.obj x, Discrete.mk (secOfTm a a_tp (σ.obj x))⟩)
        (hp : HEq p1 p2),
        (⟨secOfTm (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc, a_tp]) x, p1⟩ :
          Σ a' : (toCoreAsSmallEquiv (σ ≫ A)).obj x, (toCoreAsSmallEquiv (w ≫ B)).obj ⟨x, Discrete.mk a'⟩) ≍
        (⟨secOfTm a a_tp (σ.obj x), p2⟩ :
          Σ a' : (toCoreAsSmallEquiv A).obj (σ.obj x), (toCoreAsSmallEquiv B).obj ⟨σ.obj x, Discrete.mk a'⟩) := by
      rintro _ rfl p1 p2 hp
      exact heq_of_eq (Sigma.ext ha hp)
    exact aux (DiscreteU.substWk σ A (σ ≫ A) rfl) hwk _ _ ((h1 _ _).trans (hb.trans (h1 _ _).symm))
  pair_tp B a a_tp b b_tp := tmOfSec_tp ..
  fst {Γ A} B s s_tp :=
    tmOfSec A (fun x => (sigSecOfTm s s_tp x).1)
      (fun {x y} f => congrArg Sigma.fst (sigSecOfTm_natural s s_tp f))
  fst_tp B s s_tp := tmOfSec_tp ..
  snd {Γ A} B s s_tp :=
    let f1 := tmOfSec A (fun x => (sigSecOfTm s s_tp x).1)
      (fun {x y} f => congrArg Sigma.fst (sigSecOfTm_natural s s_tp f))
    tmOfSec (DiscreteU.sec A f1 (tmOfSec_tp ..) ≫ B)
      (fun x =>
        (eqToHom (show (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk (sigSecOfTm s s_tp x).1⟩ =
            (toCoreAsSmallEquiv (DiscreteU.sec A f1 (tmOfSec_tp ..) ≫ B)).obj x by
          exact (congrArg (toCoreAsSmallEquiv B).obj
            ((DiscreteU_sec_obj A f1 (tmOfSec_tp ..) x).trans
              (congrArg (fun u => (⟨x, Discrete.mk u⟩ : DiscreteU.ext A)) (secOfTm_tmOfSec A _ _ x)))).symm) :
          (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk (sigSecOfTm s s_tp x).1⟩ ⟶
            (toCoreAsSmallEquiv (DiscreteU.sec A f1 (tmOfSec_tp ..) ≫ B)).obj x) (sigSecOfTm s s_tp x).2)
      (fun {x y} f => by
        have hnat := sigSecOfTm_natural s s_tp f
        have ha : (toCoreAsSmallEquiv A).map f (sigSecOfTm s s_tp x).1 = (sigSecOfTm s s_tp y).1 :=
          congrArg Sigma.fst hnat
        have h2 := (Sigma.ext_iff.mp hnat).2
        have hx : (DiscreteU.sec A f1 (tmOfSec_tp ..)).obj x = ⟨x, Discrete.mk (sigSecOfTm s s_tp x).1⟩ :=
          (DiscreteU_sec_obj A f1 (tmOfSec_tp ..) x).trans
            (congrArg (fun u => (⟨x, Discrete.mk u⟩ : DiscreteU.ext A)) (secOfTm_tmOfSec A _ _ x))
        have hy : (DiscreteU.sec A f1 (tmOfSec_tp ..)).obj y = ⟨y, Discrete.mk (sigSecOfTm s s_tp y).1⟩ :=
          (DiscreteU_sec_obj A f1 (tmOfSec_tp ..) y).trans
            (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) (secOfTm_tmOfSec A _ _ y))
        have hsec := DiscreteU_sec_map A f1 (tmOfSec_tp ..) f hx hy ha
        have h1 : ∀ {p q : DiscreteU.ext A} (hpq : p = q) (v : (toCoreAsSmallEquiv B).obj p),
            (toCoreAsSmallEquiv B).map (eqToHom hpq) v =
              (eqToHom (congrArg (toCoreAsSmallEquiv B).obj hpq)) v := by
          rintro _ _ rfl v; rw [eqToHom_refl, (toCoreAsSmallEquiv B).map_id]; rfl
        have hstep : (toCoreAsSmallEquiv B).map ((DiscreteU.sec A f1 (tmOfSec_tp ..)).map f)
            ((eqToHom (congrArg (toCoreAsSmallEquiv B).obj hx).symm) (sigSecOfTm s s_tp x).2) =
            (toCoreAsSmallEquiv B).map (eqToHom hy.symm)
              ((toCoreAsSmallEquiv B).map (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) ha))
                ((toCoreAsSmallEquiv B).map (discreteExtHomFwd A f (sigSecOfTm s s_tp x).1)
                  ((toCoreAsSmallEquiv B).map (eqToHom hx)
                    ((eqToHom (congrArg (toCoreAsSmallEquiv B).obj hx).symm) (sigSecOfTm s s_tp x).2)))) := by
          refine (congrArg (fun u => (toCoreAsSmallEquiv B).map u _) hsec).trans ?_
          erw [(toCoreAsSmallEquiv B).map_comp, (toCoreAsSmallEquiv B).map_comp, (toCoreAsSmallEquiv B).map_comp]
          rfl
        refine hstep.trans ?_
        rw [h1 hx, h1 hy.symm, typeCat_eqToHom_trans, typeCat_eqToHom_refl]
        congr 1
        have aux : ∀ (a' : (toCoreAsSmallEquiv A).obj y) (ha' : a' = (sigSecOfTm s s_tp y).1)
            (v : (toCoreAsSmallEquiv B).obj ⟨y, Discrete.mk a'⟩)
            (hv : HEq v (sigSecOfTm s s_tp y).2),
            (toCoreAsSmallEquiv B).map (eqToHom (congrArg (fun u => (⟨y, Discrete.mk u⟩ : DiscreteU.ext A)) ha')) v =
              (sigSecOfTm s s_tp y).2 := by
          rintro _ rfl v hv; erw [eqToHom_refl, (toCoreAsSmallEquiv B).map_id]; exact eq_of_heq hv
        exact aux _ ha _ h2)
  snd_tp B s s_tp := tmOfSec_tp ..
  fst_pair {Γ A} B a a_tp b b_tp := by
    refine Eq.trans ?_ (tmOfSec_secOfTm a a_tp)
    apply tmOfSec_eq_of_sec_eq
    intro x
    exact congrArg Sigma.fst (sigSecOfTm_sigValMk _ _ x)
  snd_pair {Γ A} B a a_tp b b_tp := by
    dsimp only
    refine Eq.trans ?_ (tmOfSec_secOfTm b b_tp)
    refine tmOfSec_eq_of_ty_eq ?_ _ _ (fun x => ?_)
    · have aux : ∀ (t : Γ ⟶ DiscreteU.Tm) (ht : t = a) (htp : t ≫ DiscreteU.tp = A),
          DiscreteU.sec A t htp ≫ B = DiscreteU.sec A a a_tp ≫ B := by
        rintro _ rfl _; rfl
      refine aux _ ?_ _
      refine Eq.trans ?_ (tmOfSec_secOfTm a a_tp)
      apply tmOfSec_eq_of_sec_eq
      intro x
      exact congrArg Sigma.fst (sigSecOfTm_sigValMk _ _ x)
    · have h1 : ∀ {X Y : Type 0} (h : X = Y) (v : X), HEq ((eqToHom h : X ⟶ Y) v) v := by
        rintro _ _ rfl v; rw [eqToHom_refl]; rfl
      refine (h1 _ _).trans ?_
      refine HEq.trans ?_ (h1 (congrArg (toCoreAsSmallEquiv B).obj (DiscreteU_sec_obj A a a_tp x)) (secOfTm b b_tp x))
      exact (Sigma.ext_iff.mp (sigSecOfTm_sigValMk _ _ x)).2
  pair_fst_snd {Γ A} B s s_tp := by
    refine Eq.trans ?_ (tmOfSec_secOfTm s s_tp)
    apply tmOfSec_eq_of_sec_eq
    intro x
    have h1 : ∀ {X Y : Type 0} (h : X = Y) (v : X), HEq ((eqToHom h : X ⟶ Y) v) v := by
      rintro _ _ rfl v; rw [eqToHom_refl]; rfl
    refine Eq.trans (congrArg (sigValMk x) ?_) (sigValMk_sigSecOfTm s s_tp x)
    refine Sigma.ext ?_ ?_
    · exact secOfTm_tmOfSec A _ _ x
    · refine (h1 _ _).trans ?_
      erw [secOfTm_tmOfSec]
      exact h1 _ _

/-- Mixed `Sigma` for `(DiscreteU, U1) → U1`, delegating to `PolymorphicSigma U.{0, 4} U1 U1`. -/
def discreteLeftSig {U1 : UnstructuredUniverse Ctx.{4}}
    (S : PolymorphicSigma U.{0, 4} U1 U1) :
    PolymorphicSigma DiscreteU U1 U1 where
  Sig {Γ A} B := S.Sig (A := A ≫ embed.mapTy) B
  Sig_comp σ A σA eq B := by
    rw [DiscreteU_substWk_eq]
    exact S.Sig_comp σ (A ≫ embed.mapTy) (σA := σA ≫ embed.mapTy)
      (by rw [← Category.assoc σ A embed.mapTy, eq]) B
  pair {Γ A} B a a_tp b b_tp :=
    S.pair (A := A ≫ embed.mapTy) B (a ≫ embed.mapTm)
      (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
      b (by rw [← DiscreteU_sec_eq]; exact b_tp)
  pair_comp {Γ Δ} σ {A σA} eq B a a_tp b b_tp := by
    have h := S.pair_comp σ (A := A ≫ embed.mapTy) (σA := σA ≫ embed.mapTy)
      (by rw [← Category.assoc σ A embed.mapTy, eq]) B (a ≫ embed.mapTm)
      (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
      b (by rw [← DiscreteU_sec_eq]; exact b_tp)
    have hcomp : (σ ≫ a) ≫ embed.mapTm = σ ≫ a ≫ embed.mapTm := Category.assoc ..
    have hwk := DiscreteU_substWk_eq σ A eq
    have aux : ∀ (w : DiscreteU.ext σA ⟶ U.{0, 4}.ext (A ≫ embed.mapTy))
        (hw : w = U.{0, 4}.substWk σ (A ≫ embed.mapTy) (σA ≫ embed.mapTy)
          (by rw [← Category.assoc σ A embed.mapTy, eq]))
        (t : Δ ⟶ U.{0, 4}.Tm) (ht : t = σ ≫ a ≫ embed.mapTm)
        (htp : t ≫ U.{0, 4}.tp = σA ≫ embed.mapTy)
        (hbtp : (σ ≫ b) ≫ U1.tp = U.{0, 4}.sec (σA ≫ embed.mapTy) t htp ≫ w ≫ B),
        S.pair (A := σA ≫ embed.mapTy) (w ≫ B) t htp (σ ≫ b) hbtp =
          σ ≫ S.pair (A := A ≫ embed.mapTy) B (a ≫ embed.mapTm)
            (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
            b (by rw [← DiscreteU_sec_eq]; exact b_tp) := by
      rintro _ rfl _ rfl htp hbtp; exact h
    exact aux _ hwk _ hcomp _ _
  pair_tp B a a_tp b b_tp := S.pair_tp ..
  fst {Γ A} B s s_tp :=
    embed.pb.lift (S.fst (A := A ≫ embed.mapTy) B s s_tp) A (S.fst_tp ..)
  fst_tp B s s_tp := embed.pb.lift_snd ..
  snd {Γ A} B s s_tp := S.snd (A := A ≫ embed.mapTy) B s s_tp
  snd_tp {Γ A} B s s_tp := by
    have h := S.snd_tp (A := A ≫ embed.mapTy) B s s_tp
    rw [DiscreteU_sec_eq]
    have hl : embed.pb.lift (S.fst (A := A ≫ embed.mapTy) B s s_tp) A (S.fst_tp ..) ≫ embed.mapTm =
        S.fst (A := A ≫ embed.mapTy) B s s_tp := embed.pb.lift_fst ..
    have aux : ∀ (t : Γ ⟶ U.{0, 4}.Tm) (ht : t = S.fst (A := A ≫ embed.mapTy) B s s_tp)
        (htp : t ≫ U.{0, 4}.tp = A ≫ embed.mapTy),
        S.snd (A := A ≫ embed.mapTy) B s s_tp ≫ U1.tp = U.{0, 4}.sec (A ≫ embed.mapTy) t htp ≫ B := by
      rintro _ rfl htp; exact h
    exact aux _ hl _
  fst_pair {Γ A} B a a_tp b b_tp := by
    apply embed.pb.hom_ext
    · rw [embed.pb.lift_fst]
      exact S.fst_pair (A := A ≫ embed.mapTy) B (a ≫ embed.mapTm) _ b _
    · rw [embed.pb.lift_snd, a_tp]
  snd_pair B a a_tp b b_tp := S.snd_pair ..
  pair_fst_snd {Γ A} B s s_tp := by
    have h := S.pair_fst_snd (A := A ≫ embed.mapTy) B s s_tp
    have hl : embed.pb.lift (S.fst (A := A ≫ embed.mapTy) B s s_tp) A (S.fst_tp ..) ≫ embed.mapTm =
        S.fst (A := A ≫ embed.mapTy) B s s_tp := embed.pb.lift_fst ..
    have aux : ∀ (t : Γ ⟶ U.{0, 4}.Tm) (ht : t = S.fst (A := A ≫ embed.mapTy) B s s_tp)
        (htp : t ≫ U.{0, 4}.tp = A ≫ embed.mapTy)
        (hsnd : S.snd (A := A ≫ embed.mapTy) B s s_tp ≫ U1.tp = U.{0, 4}.sec (A ≫ embed.mapTy) t htp ≫ B),
        S.pair (A := A ≫ embed.mapTy) B t htp (S.snd (A := A ≫ embed.mapTy) B s s_tp) hsnd = s := by
      rintro _ rfl htp hsnd; exact h
    exact aux _ hl _ _

/-- Mixed `Sigma` for `(U0, DiscreteU) → U0`, delegating to `PolymorphicSigma U0 U.{0, 4} U0`. -/
def discreteRightSig {U0 : UnstructuredUniverse Ctx.{4}}
    (S : PolymorphicSigma U0 U.{0, 4} U0) :
    PolymorphicSigma U0 DiscreteU U0 where
  Sig {Γ A} B := S.Sig (B ≫ embed.mapTy)
  Sig_comp σ A σA eq B := by
    simpa only [Category.assoc] using S.Sig_comp σ A eq (B ≫ embed.mapTy)
  pair {Γ A} B a a_tp b b_tp :=
    S.pair (B ≫ embed.mapTy) a a_tp (b ≫ embed.mapTm)
      (by rw [Category.assoc b embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc b, b_tp, Category.assoc])
  pair_comp {Γ Δ} σ {A σA} eq B a a_tp b b_tp := by
    have h := S.pair_comp σ (A := A) (σA := σA) eq (B ≫ embed.mapTy) a a_tp (b ≫ embed.mapTm)
      (by rw [Category.assoc b embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc b, b_tp, Category.assoc])
    have hb : (σ ≫ b) ≫ embed.mapTm = σ ≫ b ≫ embed.mapTm := Category.assoc ..
    have hB : (U0.substWk σ A σA eq ≫ B) ≫ embed.mapTy = U0.substWk σ A σA eq ≫ B ≫ embed.mapTy :=
      Category.assoc ..
    have aux : ∀ (B' : U0.ext σA ⟶ U.{0, 4}.Ty) (hB' : B' = U0.substWk σ A σA eq ≫ B ≫ embed.mapTy)
        (b' : Δ ⟶ U.{0, 4}.Tm) (hb' : b' = σ ≫ b ≫ embed.mapTm)
        (hbtp : b' ≫ U.{0, 4}.tp = U0.sec σA (σ ≫ a) (by rw [Category.assoc, a_tp, eq]) ≫ B'),
        S.pair B' (σ ≫ a) (by rw [Category.assoc, a_tp, eq]) b' hbtp =
          σ ≫ S.pair (B ≫ embed.mapTy) a a_tp (b ≫ embed.mapTm)
            (by rw [Category.assoc b embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc b, b_tp, Category.assoc]) := by
      rintro _ rfl _ rfl hbtp; exact h
    exact aux _ hB _ hb _
  pair_tp B a a_tp b b_tp := S.pair_tp ..
  fst B s s_tp := S.fst (B ≫ embed.mapTy) s s_tp
  fst_tp B s s_tp := S.fst_tp ..
  snd {Γ A} B s s_tp :=
    embed.pb.lift (S.snd (B ≫ embed.mapTy) s s_tp) (U0.sec A (S.fst (B ≫ embed.mapTy) s s_tp) (S.fst_tp ..) ≫ B)
      (by rw [S.snd_tp, Category.assoc])
  snd_tp B s s_tp := embed.pb.lift_snd ..
  fst_pair B a a_tp b b_tp := S.fst_pair ..
  snd_pair B a a_tp b b_tp := by
    apply embed.pb.hom_ext
    · rw [embed.pb.lift_fst, S.snd_pair]
    · rw [embed.pb.lift_snd, b_tp]
      congr 2
      exact S.fst_pair ..
  pair_fst_snd {Γ A} B s s_tp := by
    have h := S.pair_fst_snd (B ≫ embed.mapTy) s s_tp
    have hl : embed.pb.lift (S.snd (B ≫ embed.mapTy) s s_tp)
        (U0.sec A (S.fst (B ≫ embed.mapTy) s s_tp) (S.fst_tp ..) ≫ B)
        (by rw [S.snd_tp, Category.assoc]) ≫ embed.mapTm =
        S.snd (B ≫ embed.mapTy) s s_tp := embed.pb.lift_fst ..
    have aux : ∀ (t : Γ ⟶ U.{0, 4}.Tm) (ht : t = S.snd (B ≫ embed.mapTy) s s_tp)
        (htp : t ≫ U.{0, 4}.tp = U0.sec A (S.fst (B ≫ embed.mapTy) s s_tp) (S.fst_tp ..) ≫ B ≫ embed.mapTy),
        S.pair (B ≫ embed.mapTy) (S.fst (B ≫ embed.mapTy) s s_tp) (S.fst_tp ..) t htp = s := by
      rintro _ rfl htp; exact h
    exact aux _ hl _

instance : uHomSeq.SigSeq where
  polySig
  | 0, 0, _, _ => discreteMonomorphicSig
  | 0, 1, _, _ => discreteLeftSig USig.{0, 1, 4}
  | 0, 2, _, _ => discreteLeftSig USig.{0, 2, 4}
  | 0, 3, _, _ => discreteLeftSig USig.{0, 3, 4}
  | 1, 0, _, _ => discreteRightSig USig.{1, 0, 4}
  | 1, 1, _, _ => USig.{1, 1, 4}
  | 1, 2, _, _ => USig.{1, 2, 4}
  | 1, 3, _, _ => USig.{1, 3, 4}
  | 2, 0, _, _ => discreteRightSig USig.{2, 0, 4}
  | 2, 1, _, _ => USig.{2, 1, 4}
  | 2, 2, _, _ => USig.{2, 2, 4}
  | 2, 3, _, _ => USig.{2, 3, 4}
  | 3, 0, _, _ => discreteRightSig USig.{3, 0, 4}
  | 3, 1, _, _ => USig.{3, 1, 4}
  | 3, 2, _, _ => USig.{3, 2, 4}
  | 3, 3, _, _ => USig.{3, 3, 4}
  | _, _ + 4, _, jlen => by simp [uHomSeq] at jlen; omega
  | _ + 4, _, ilen, _ => by simp [uHomSeq] at ilen; omega

end DiscreteSigma

/-! ## `IdSeq SetModel.uHomSeq` -/

section DiscreteId

/-- Identity type functor `Γ ⥤ Type 0` for `DiscreteU`, whose postcomposition with
`discreteFunctor` is definitionally `FunctorOperation.Id`. -/
def discreteIdFunctor {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    {a0 a1 : Γ ⟶ DiscreteU.Tm}
    (ha0 : a0 ≫ DiscreteU.tp = A) (ha1 : a1 ≫ DiscreteU.tp = A) :
    Γ ⥤ Type 0 where
  obj x := PGrpd.objFiber' (tm_forget_eq ha0) x ⟶ PGrpd.objFiber' (tm_forget_eq ha1) x
  map {x y} f := TypeCat.ofHom fun g =>
    inv (PGrpd.mapFiber' (tm_forget_eq ha0) f) ≫
      ((toCoreAsSmallEquiv (A ≫ embed.mapTy)).map f).map g ≫
      PGrpd.mapFiber' (tm_forget_eq ha1) f
  map_id x := by
    ext g
    have h := FunctorOperation.IdMap_id (tm_forget_eq ha0) (tm_forget_eq ha1) x
    exact congrArg Discrete.as (CategoryTheory.Functor.congr_obj h (Discrete.mk g))
  map_comp {x y z} f₁ f₂ := by
    ext g
    have h := FunctorOperation.IdMap_comp (tm_forget_eq ha0) (tm_forget_eq ha1) f₁ f₂
    exact congrArg Discrete.as (CategoryTheory.Functor.congr_obj h (Discrete.mk g))

def discreteId {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (a0 a1 : Γ ⟶ DiscreteU.Tm)
    (ha0 : a0 ≫ DiscreteU.tp = A) (ha1 : a1 ≫ DiscreteU.tp = A) :
    Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm (discreteIdFunctor ha0 ha1)

lemma discreteId_comp_embedTy {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (a0 a1 : Γ ⟶ DiscreteU.Tm)
    (ha0 : a0 ≫ DiscreteU.tp = A) (ha1 : a1 ≫ DiscreteU.tp = A) :
    discreteId a0 a1 ha0 ha1 ≫ embed.mapTy =
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).Id (A := A ≫ embed.mapTy)
        (a0 ≫ embed.mapTm) (a1 ≫ embed.mapTm)
        (by rw [Category.assoc a0 embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a0, ha0])
        (by rw [Category.assoc a1 embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a1, ha1]) := by
  apply toCoreAsSmallEquiv.injective
  have hL : toCoreAsSmallEquiv (discreteId a0 a1 ha0 ha1 ≫ embed.mapTy) =
      discreteIdFunctor ha0 ha1 ⋙ discreteFunctor := by
    change toCoreAsSmallEquiv (discreteId a0 a1 ha0 ha1) ⋙ discreteFunctor = _
    rw [discreteId, Equiv.apply_symm_apply]
  have hR : toCoreAsSmallEquiv
      ((UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).Id (A := A ≫ embed.mapTy)
        (a0 ≫ embed.mapTm) (a1 ≫ embed.mapTm)
        (by rw [Category.assoc a0 embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a0, ha0])
        (by rw [Category.assoc a1 embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a1, ha1])) =
      FunctorOperation.Id (tm_forget_eq ha0) (tm_forget_eq ha1) := by
    change toCoreAsSmallEquiv (toCoreAsSmallEquiv.symm
      (FunctorOperation.Id (tm_forget_eq ha0) (tm_forget_eq ha1))) = _
    exact Equiv.apply_symm_apply _ _
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
  apply Discrete.functor_ext
  intro g
  rfl

def discreteIdIntro : PolymorphicIdIntro DiscreteU DiscreteU where
  Id := discreteId
  Id_comp {Γ Δ} σ {A} a0 a1 ha0 ha1 := by
    apply toCoreAsSmallEquiv.injective
    erw [toCoreAsSmallEquiv_apply_comp_left, discreteId, discreteId,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
    ext g; rfl
  refl {Γ A} a ha :=
    embed.pb.lift
      ((UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl (A := A ≫ embed.mapTy)
        (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, ha]))
      (discreteId a a ha ha)
      (by rw [(UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl_tp, discreteId_comp_embedTy])
  refl_comp {Γ Δ} σ {A} a ha := by
    apply embed.pb.hom_ext
    · have h1 : embed.pb.lift
          ((UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl
            (A := (σ ≫ A) ≫ embed.mapTy) ((σ ≫ a) ≫ embed.mapTm)
            (by rw [Category.assoc (σ ≫ a) embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc (σ ≫ a),
                    Category.assoc σ a, ha]))
          (discreteId (σ ≫ a) (σ ≫ a) (by rw [Category.assoc, ha]) (by rw [Category.assoc, ha]))
          (by rw [(UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl_tp, discreteId_comp_embedTy]) ≫
          embed.mapTm =
          (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl
            (A := (σ ≫ A) ≫ embed.mapTy) ((σ ≫ a) ≫ embed.mapTm)
            (by rw [Category.assoc (σ ≫ a) embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc (σ ≫ a),
                    Category.assoc σ a, ha]) :=
        embed.pb.lift_fst ..
      have h2 : (σ ≫ embed.pb.lift
          ((UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl
            (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
            (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, ha]))
          (discreteId a a ha ha)
          (by rw [(UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl_tp, discreteId_comp_embedTy])) ≫
          embed.mapTm =
          σ ≫ (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl
            (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
            (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, ha]) :=
        (Category.assoc ..).trans (congrArg (σ ≫ ·) (embed.pb.lift_fst ..))
      refine h1.trans (Eq.trans ?_ h2.symm)
      have h := (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl_comp σ
        (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, ha])
      have aux : ∀ (sA : Δ ⟶ U.{0, 4}.Ty) (hsA : sA = σ ≫ A ≫ embed.mapTy)
          (sa : Δ ⟶ U.{0, 4}.Tm) (hsa : sa = σ ≫ a ≫ embed.mapTm)
          (htp : sa ≫ U.{0, 4}.tp = sA),
          (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl (A := sA) sa htp =
            σ ≫ (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl
              (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
              (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, ha]) := by
        rintro _ rfl _ rfl htp; exact h
      exact aux _ (Category.assoc ..) _ (Category.assoc ..) _
    · rw [embed.pb.lift_snd, Category.assoc, embed.pb.lift_snd]
      apply toCoreAsSmallEquiv.injective
      erw [toCoreAsSmallEquiv_apply_comp_left, discreteId, discreteId,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
      ext g; rfl
  refl_tp a ha := embed.pb.lift_snd ..

/-- `discreteIdIntro.weakenId a a_tp ≫ embed.mapTy` equals `UPath.polymorphicIdIntro.weakenId (a ≫ embed.mapTm)`. -/
lemma discreteIdIntro_weakenId_comp_embedTy {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (a : Γ ⟶ DiscreteU.Tm) (a_tp : a ≫ DiscreteU.tp = A) :
    discreteIdIntro.weakenId a a_tp ≫ embed.mapTy =
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).weakenId
        (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) := by
  dsimp only [PolymorphicIdIntro.weakenId, discreteIdIntro]
  rw [discreteId_comp_embedTy]
  have aux : ∀ (t1 t2 : DiscreteU.ext A ⟶ U.{0, 4}.Tm)
      (ht1 : t1 = U.{0, 4}.disp (A ≫ embed.mapTy) ≫ a ≫ embed.mapTm)
      (ht2 : t2 = U.{0, 4}.var (A ≫ embed.mapTy))
      (htp1 : t1 ≫ U.{0, 4}.tp = (DiscreteU.disp A ≫ A) ≫ embed.mapTy)
      (htp2 : t2 ≫ U.{0, 4}.tp = (DiscreteU.disp A ≫ A) ≫ embed.mapTy),
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).Id t1 t2 htp1 htp2 =
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).Id
          (A := U.{0, 4}.disp (A ≫ embed.mapTy) ≫ A ≫ embed.mapTy)
          (U.{0, 4}.disp (A ≫ embed.mapTy) ≫ a ≫ embed.mapTm)
          (U.{0, 4}.var (A ≫ embed.mapTy))
          (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          (U.{0, 4}.var_tp _) := by
    rintro _ _ rfl rfl htp1 htp2
    have hA : (DiscreteU.disp A ≫ A) ≫ embed.mapTy = U.{0, 4}.disp (A ≫ embed.mapTy) ≫ A ≫ embed.mapTy :=
      Category.assoc ..
    have auxA : ∀ (B : U.{0, 4}.ext (A ≫ embed.mapTy) ⟶ U.{0, 4}.Ty)
        (hB : B = U.{0, 4}.disp (A ≫ embed.mapTy) ≫ A ≫ embed.mapTy)
        (hp1 : (U.{0, 4}.disp (A ≫ embed.mapTy) ≫ a ≫ embed.mapTm) ≫ U.{0, 4}.tp = B)
        (hp2 : U.{0, 4}.var (A ≫ embed.mapTy) ≫ U.{0, 4}.tp = B),
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).Id
          (A := B) (U.{0, 4}.disp (A ≫ embed.mapTy) ≫ a ≫ embed.mapTm) (U.{0, 4}.var (A ≫ embed.mapTy)) hp1 hp2 =
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).Id
          (A := U.{0, 4}.disp (A ≫ embed.mapTy) ≫ A ≫ embed.mapTy)
          (U.{0, 4}.disp (A ≫ embed.mapTy) ≫ a ≫ embed.mapTm) (U.{0, 4}.var (A ≫ embed.mapTy))
          (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          (U.{0, 4}.var_tp _) := by
      rintro _ rfl _ _; rfl
    exact auxA _ hA htp1 htp2
  exact aux _ _ (Category.assoc ..) (DiscreteU_var_comp_embed A) _ _

lemma discreteIdIntro_motiveCtx_eq {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (a : Γ ⟶ DiscreteU.Tm) (a_tp : a ≫ DiscreteU.tp = A) :
    discreteIdIntro.motiveCtx a a_tp =
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveCtx
        (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) :=
  congrArg U.{0, 4}.ext (discreteIdIntro_weakenId_comp_embedTy a a_tp)

lemma U_eqToHom_var {X : Ctx.{4}} {W₁ W₂ : X ⟶ U.{0, 4}.Ty} (hW : W₁ = W₂) :
    eqToHom (congrArg U.{0, 4}.ext hW) ≫ U.{0, 4}.var W₂ = U.{0, 4}.var W₁ := by
  subst hW; rw [eqToHom_refl, Category.id_comp]

lemma U_eqToHom_disp {X : Ctx.{4}} {W₁ W₂ : X ⟶ U.{0, 4}.Ty} (hW : W₁ = W₂) :
    eqToHom (congrArg U.{0, 4}.ext hW) ≫ U.{0, 4}.disp W₂ = U.{0, 4}.disp W₁ := by
  subst hW; rw [eqToHom_refl, Category.id_comp]

lemma discreteIdIntro_reflInst_eq {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    (a : Γ ⟶ DiscreteU.Tm) (a_tp : a ≫ DiscreteU.tp = A) :
    discreteIdIntro.reflInst a a_tp ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp) =
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).reflInst
        (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) := by
  have heqW := discreteIdIntro_weakenId_comp_embedTy a a_tp
  apply (U.{0, 4}.disp_pullback _).hom_ext
  · have hvar_d : discreteIdIntro.reflInst a a_tp ≫ DiscreteU.var (discreteIdIntro.weakenId a a_tp) =
        discreteIdIntro.refl a a_tp :=
      substCons_var DiscreteU ..
    have hL : (discreteIdIntro.reflInst a a_tp ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp)) ≫
        U.{0, 4}.var _ = discreteIdIntro.refl a a_tp ≫ embed.mapTm :=
      calc (discreteIdIntro.reflInst a a_tp ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp)) ≫ U.{0, 4}.var _
          = discreteIdIntro.reflInst a a_tp ≫ (eqToHom (congrArg U.{0, 4}.ext heqW) ≫ U.{0, 4}.var _) :=
            Category.assoc ..
        _ = discreteIdIntro.reflInst a a_tp ≫ U.{0, 4}.var (discreteIdIntro.weakenId a a_tp ≫ embed.mapTy) :=
            congrArg (discreteIdIntro.reflInst a a_tp ≫ ·) (U_eqToHom_var heqW)
        _ = discreteIdIntro.reflInst a a_tp ≫ (DiscreteU.var (discreteIdIntro.weakenId a a_tp) ≫ embed.mapTm) :=
            congrArg (discreteIdIntro.reflInst a a_tp ≫ ·) (DiscreteU_var_comp_embed _).symm
        _ = (discreteIdIntro.reflInst a a_tp ≫ DiscreteU.var (discreteIdIntro.weakenId a a_tp)) ≫ embed.mapTm :=
            (Category.assoc ..).symm
        _ = discreteIdIntro.refl a a_tp ≫ embed.mapTm :=
            congrArg (· ≫ embed.mapTm) hvar_d
    have hR : (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).reflInst
        (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) ≫
        U.{0, 4}.var _ =
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).refl
          (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
          (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) :=
      substCons_var U.{0, 4} ..
    exact hL.trans ((embed.pb.lift_fst ..).trans hR.symm)
  · have hdisp_d : discreteIdIntro.reflInst a a_tp ≫ U.{0, 4}.disp (discreteIdIntro.weakenId a a_tp ≫ embed.mapTy) =
        DiscreteU.substCons (𝟙 Γ) A a (by rw [Category.id_comp]; exact a_tp) :=
      substCons_disp DiscreteU ..
    have hL : (discreteIdIntro.reflInst a a_tp ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp)) ≫
        U.{0, 4}.disp _ = DiscreteU.substCons (𝟙 Γ) A a (by rw [Category.id_comp]; exact a_tp) :=
      (Category.assoc ..).trans ((congrArg (discreteIdIntro.reflInst a a_tp ≫ ·) (U_eqToHom_disp heqW)).trans hdisp_d)
    have hR : (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).reflInst
        (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) ≫
        U.{0, 4}.disp _ =
        U.{0, 4}.substCons (𝟙 Γ) (A ≫ embed.mapTy) (a ≫ embed.mapTm)
          (by rw [Category.id_comp, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) :=
      substCons_disp U.{0, 4} ..
    exact hL.trans ((DiscreteU_substCons_eq (𝟙 Γ) A a (by rw [Category.id_comp]; exact a_tp)).trans hR.symm)

lemma discreteIdIntro_motiveCtx_comp_eq {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) {A : Γ ⟶ DiscreteU.Ty}
    (a : Γ ⟶ DiscreteU.Tm) (a_tp : a ≫ DiscreteU.tp = A) :
    discreteIdIntro.motiveCtx (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp]) =
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveCtx
        (A := σ ≫ A ≫ embed.mapTy) (σ ≫ a ≫ embed.mapTm)
        (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) := by
  have h1 := discreteIdIntro_motiveCtx_eq (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp])
  have aux : ∀ (sA : Δ ⟶ U.{0, 4}.Ty) (hsA : sA = σ ≫ A ≫ embed.mapTy)
      (sa : Δ ⟶ U.{0, 4}.Tm) (hsa : sa = σ ≫ a ≫ embed.mapTm)
      (htp : sa ≫ U.{0, 4}.tp = sA),
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveCtx (A := sA) sa htp =
      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveCtx
        (A := σ ≫ A ≫ embed.mapTy) (σ ≫ a ≫ embed.mapTm)
        (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) := by
    rintro _ rfl _ rfl _; rfl
  exact h1.trans (aux _ (Category.assoc ..) _ (Category.assoc ..) _)

lemma discreteIdIntro_motiveSubst_eq {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) {A : Γ ⟶ DiscreteU.Ty}
    (a : Γ ⟶ DiscreteU.Tm) (a_tp : a ≫ DiscreteU.tp = A) :
    discreteIdIntro.motiveSubst σ a a_tp rfl ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp) =
      eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) ≫
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveSubst
          (A := A ≫ embed.mapTy) σ (a ≫ embed.mapTm)
          (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          rfl := by
  have heqW := discreteIdIntro_weakenId_comp_embedTy a a_tp
  have heqW' : discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp]) ≫ embed.mapTy =
      eqToHom (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)) ≫
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).weakenId
          (A := σ ≫ A ≫ embed.mapTy) (σ ≫ a ≫ embed.mapTm)
          (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) := by
    have h0 := discreteIdIntro_weakenId_comp_embedTy (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp])
    have aux : ∀ (sA : Δ ⟶ U.{0, 4}.Ty) (hsA : sA = σ ≫ A ≫ embed.mapTy)
        (sa : Δ ⟶ U.{0, 4}.Tm) (hsa : sa = σ ≫ a ≫ embed.mapTm)
        (htp : sa ≫ U.{0, 4}.tp = sA),
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).weakenId (A := sA) sa htp =
        eqToHom (congrArg U.{0, 4}.ext hsA) ≫
          (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).weakenId
            (A := σ ≫ A ≫ embed.mapTy) (σ ≫ a ≫ embed.mapTm)
            (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) := by
      rintro _ rfl _ rfl _; rw [eqToHom_refl, Category.id_comp]
    exact h0.trans (aux _ (Category.assoc ..) _ (Category.assoc ..) _)
  have hvar2 : ∀ {X Y : Ctx.{4}} (hXY : X = Y) (W : Y ⟶ U.{0, 4}.Ty)
      (hExt : U.{0, 4}.ext (eqToHom hXY ≫ W) = U.{0, 4}.ext W),
      eqToHom hExt ≫ U.{0, 4}.var W = U.{0, 4}.var (eqToHom hXY ≫ W) := by
    rintro _ _ rfl W hExt
    revert hExt
    rw [eqToHom_refl, Category.id_comp]
    intro hExt
    rw [eqToHom_refl, Category.id_comp]
  have hdisp2 : ∀ {X Y : Ctx.{4}} (hXY : X = Y) (W : Y ⟶ U.{0, 4}.Ty)
      (hExt : U.{0, 4}.ext (eqToHom hXY ≫ W) = U.{0, 4}.ext W),
      eqToHom hExt ≫ U.{0, 4}.disp W = U.{0, 4}.disp (eqToHom hXY ≫ W) ≫ eqToHom hXY := by
    rintro _ _ rfl W hExt
    revert hExt
    rw [eqToHom_refl, Category.id_comp]
    intro hExt
    rw [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hext_eq : ∀ {X Y : Ctx.{4}} (hXY : X = Y) (W : Y ⟶ U.{0, 4}.Ty),
      U.{0, 4}.ext (eqToHom hXY ≫ W) = U.{0, 4}.ext W := by
    rintro _ _ rfl W; rw [eqToHom_refl, Category.id_comp]
  apply (U.{0, 4}.disp_pullback _).hom_ext
  · have hvar_d : discreteIdIntro.motiveSubst σ a a_tp rfl ≫ DiscreteU.var (discreteIdIntro.weakenId a a_tp) =
        DiscreteU.var (discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp])) :=
      substWk_var DiscreteU ..
    have hL : (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp)) ≫
        U.{0, 4}.var _ = U.{0, 4}.var (discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp]) ≫ embed.mapTy) :=
      (Category.assoc ..).trans
        ((congrArg (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ ·) (U_eqToHom_var heqW)).trans
          ((congrArg (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ ·) (DiscreteU_var_comp_embed _).symm).trans
            ((Category.assoc ..).symm.trans
              ((congrArg (· ≫ embed.mapTm) hvar_d).trans (DiscreteU_var_comp_embed _)))))
    have hR : (eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) ≫
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveSubst
          (A := A ≫ embed.mapTy) σ (a ≫ embed.mapTm)
          (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          rfl) ≫
        U.{0, 4}.var _ = U.{0, 4}.var (discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp]) ≫ embed.mapTy) := by
      have hsplit : eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) =
          eqToHom (congrArg U.{0, 4}.ext heqW') ≫
          eqToHom (hext_eq (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)) _) :=
        (eqToHom_trans ..).symm
      exact (Category.assoc ..).trans
        ((congrArg (eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) ≫ ·) (substWk_var U.{0, 4} ..)).trans
          ((congrArg (· ≫ U.{0, 4}.var _) hsplit).trans
            ((Category.assoc ..).trans
              ((congrArg (eqToHom (congrArg U.{0, 4}.ext heqW') ≫ ·)
                (hvar2 (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)) _ _)).trans
                (U_eqToHom_var heqW')))))
    exact hL.trans hR.symm
  · have hdisp_d : discreteIdIntro.motiveSubst σ a a_tp rfl ≫ U.{0, 4}.disp (discreteIdIntro.weakenId a a_tp ≫ embed.mapTy) =
        DiscreteU.disp (discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp])) ≫
          DiscreteU.substWk σ A (σ ≫ A) rfl :=
      substWk_disp DiscreteU ..
    have hL : (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp)) ≫
        U.{0, 4}.disp _ =
        DiscreteU.disp (discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp])) ≫
          DiscreteU.substWk σ A (σ ≫ A) rfl :=
      (Category.assoc ..).trans
        ((congrArg (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ ·) (U_eqToHom_disp heqW)).trans hdisp_d)
    have hR : (eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) ≫
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveSubst
          (A := A ≫ embed.mapTy) σ (a ≫ embed.mapTm)
          (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          rfl) ≫
        U.{0, 4}.disp _ =
        DiscreteU.disp (discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp])) ≫
          DiscreteU.substWk σ A (σ ≫ A) rfl := by
      have hsplit : eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) =
          eqToHom (congrArg U.{0, 4}.ext heqW') ≫
          eqToHom (hext_eq (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)) _) :=
        (eqToHom_trans ..).symm
      have hsw : eqToHom (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)) ≫
          U.{0, 4}.substWk σ (A ≫ embed.mapTy) (σ ≫ A ≫ embed.mapTy) rfl =
          DiscreteU.substWk σ A (σ ≫ A) rfl := by
        have aux : ∀ (sA : Δ ⟶ U.{0, 4}.Ty) (hsA : sA = σ ≫ A ≫ embed.mapTy),
            eqToHom (congrArg U.{0, 4}.ext hsA) ≫ U.{0, 4}.substWk σ (A ≫ embed.mapTy) (σ ≫ A ≫ embed.mapTy) rfl =
            U.{0, 4}.substWk σ (A ≫ embed.mapTy) sA hsA.symm := by
          rintro _ rfl; rw [eqToHom_refl, Category.id_comp]
        exact (aux _ (Category.assoc σ A embed.mapTy)).trans (DiscreteU_substWk_eq σ A rfl).symm
      have hstep : eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) ≫ U.{0, 4}.disp _ =
          DiscreteU.disp (discreteIdIntro.weakenId (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp])) ≫
            eqToHom (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)) :=
        (congrArg (· ≫ U.{0, 4}.disp _) hsplit).trans
          ((Category.assoc ..).trans
            ((congrArg (eqToHom (congrArg U.{0, 4}.ext heqW') ≫ ·)
              (hdisp2 (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)) _ _)).trans
              ((Category.assoc ..).symm.trans
                (congrArg (· ≫ eqToHom (congrArg U.{0, 4}.ext (Category.assoc σ A embed.mapTy)))
                  (U_eqToHom_disp heqW')))))
      exact (Category.assoc ..).trans
        ((congrArg (eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) ≫ ·) (substWk_disp U.{0, 4} ..)).trans
          ((Category.assoc ..).symm.trans
            ((congrArg (· ≫ U.{0, 4}.substWk σ (A ≫ embed.mapTy) (σ ≫ A ≫ embed.mapTy) rfl) hstep).trans
              ((Category.assoc ..).trans (congrArg (DiscreteU.disp _ ≫ ·) hsw)))))
    exact hL.trans hR.symm

/-- `PolymorphicIdElim` from `DiscreteU` into `U2`, delegating to `PolymorphicIdElim UPath.polymorphicIdIntro U2`. -/
def discreteIdElimRight {U2 : UnstructuredUniverse Ctx.{4}}
    (E : PolymorphicIdElim (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}) U2) :
    PolymorphicIdElim discreteIdIntro U2 where
  jElim {Γ A} a a_tp C c c_tp :=
    eqToHom (discreteIdIntro_motiveCtx_eq a a_tp) ≫
      E.jElim (A := A ≫ embed.mapTy) (a ≫ embed.mapTm)
        (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
        (eqToHom (discreteIdIntro_motiveCtx_eq a a_tp).symm ≫ C)
        c
        (by rw [c_tp, ← discreteIdIntro_reflInst_eq, Category.assoc, ← Category.assoc (eqToHom _),
                eqToHom_trans, eqToHom_refl, Category.id_comp])
  jElim_comp {Γ Δ} σ {A} a a_tp C c c_tp := by
    have h := E.jElim_comp (A := A ≫ embed.mapTy) σ (a ≫ embed.mapTm)
      (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
      (eqToHom (discreteIdIntro_motiveCtx_eq a a_tp).symm ≫ C) c
      (by rw [c_tp, ← discreteIdIntro_reflInst_eq, Category.assoc, ← Category.assoc (eqToHom _),
              eqToHom_trans, eqToHom_refl, Category.id_comp])
    have hms := discreteIdIntro_motiveSubst_eq σ a a_tp
    have hC : eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp).symm ≫
        (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ C) =
        (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveSubst
          (A := A ≫ embed.mapTy) σ (a ≫ embed.mapTm)
          (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          rfl ≫
        (eqToHom (discreteIdIntro_motiveCtx_eq a a_tp).symm ≫ C) := by
      refine (Category.assoc ..).symm.trans (Eq.trans (congrArg (· ≫ C) ?_) (Category.assoc ..))
      calc eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp).symm ≫ discreteIdIntro.motiveSubst σ a a_tp rfl
          = eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp).symm ≫
              discreteIdIntro.motiveSubst σ a a_tp rfl ≫
              (eqToHom (discreteIdIntro_motiveCtx_eq a a_tp) ≫
               eqToHom (discreteIdIntro_motiveCtx_eq a a_tp).symm) := by
            rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp).symm ≫
              (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp)) ≫
              eqToHom (discreteIdIntro_motiveCtx_eq a a_tp).symm := by
            rw [Category.assoc (discreteIdIntro.motiveSubst σ a a_tp rfl)]
        _ = (eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp).symm ≫
              eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp)) ≫
            (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveSubst
              (A := A ≫ embed.mapTy) σ (a ≫ embed.mapTm)
              (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
              rfl ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp).symm := by
            rw [hms, Category.assoc, Category.assoc]
        _ = (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveSubst
              (A := A ≫ embed.mapTy) σ (a ≫ embed.mapTm)
              (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
              rfl ≫ eqToHom (discreteIdIntro_motiveCtx_eq a a_tp).symm := by
            rw [eqToHom_trans, eqToHom_refl, Category.id_comp]
    conv_rhs => rw [← Category.assoc, hms, Category.assoc]
    have htrans : ∀ (sA : Δ ⟶ U.{0, 4}.Ty) (hsA : sA = σ ≫ A ≫ embed.mapTy)
        (sa : Δ ⟶ U.{0, 4}.Tm) (hsa : sa = σ ≫ a ≫ embed.mapTm)
        (htp : sa ≫ U.{0, 4}.tp = sA)
        (hctx : discreteIdIntro.motiveCtx (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc σ a, a_tp]) =
          (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).motiveCtx (A := sA) sa htp)
        (hc : (σ ≫ c) ≫ U2.tp =
          (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}).reflInst (A := sA) sa htp ≫
            (eqToHom hctx.symm ≫ discreteIdIntro.motiveSubst σ a a_tp rfl ≫ C)),
        eqToHom hctx ≫ E.jElim (A := sA) sa htp (eqToHom hctx.symm ≫ discreteIdIntro.motiveSubst σ a a_tp rfl ≫ C)
          (σ ≫ c) hc =
        eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp) ≫
          E.jElim (A := σ ≫ A ≫ embed.mapTy) (σ ≫ a ≫ embed.mapTm)
            (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
            (eqToHom (discreteIdIntro_motiveCtx_comp_eq σ a a_tp).symm ≫ discreteIdIntro.motiveSubst σ a a_tp rfl ≫ C)
            (σ ≫ c)
            (by rw [hC, Category.assoc, c_tp, ← Category.assoc (UPath.polymorphicIdIntro.reflInst ..),
                    PolymorphicIdIntro.reflInst_comp_motiveSubst
                      (UPath.polymorphicIdIntro : PolymorphicIdIntro U.{0, 4} U.{0, 4}) σ (a ≫ embed.mapTm)
                      (by rw [Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp]) rfl,
                    Category.assoc, ← discreteIdIntro_reflInst_eq, Category.assoc, ← Category.assoc (eqToHom _),
                    eqToHom_trans, eqToHom_refl, Category.id_comp]) := by
      rintro _ rfl _ rfl _ _ _; rfl
    refine (htrans _ (Category.assoc ..) _ (Category.assoc ..) _ _ _).trans ?_
    congr 1
    rw [← h]
    have hEeq : ∀ (C₁ C₂ : _ ⟶ U2.Ty) (hCC : C₁ = C₂) (hc₁) (hc₂),
        E.jElim (A := σ ≫ A ≫ embed.mapTy) (σ ≫ a ≫ embed.mapTm)
          (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          C₁ (σ ≫ c) hc₁ =
        E.jElim (A := σ ≫ A ≫ embed.mapTy) (σ ≫ a ≫ embed.mapTm)
          (by rw [Category.assoc, Category.assoc a embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc a, a_tp])
          C₂ (σ ≫ c) hc₂ := by
      rintro _ _ rfl _ _; rfl
    exact hEeq _ _ hC _ _
  jElim_tp a a_tp C c c_tp := by
    rw [Category.assoc, E.jElim_tp, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  reflSubst_jElim a a_tp C c c_tp := by
    rw [← Category.assoc, discreteIdIntro_reflInst_eq, E.reflSubst_jElim]

/-- `PolymorphicIdElim` from `DiscreteU` into `DiscreteU` (lifting `discreteIdElimRight UId.{0, 4}` along `embed.pb`). -/
def discreteIdElimSelf : PolymorphicIdElim discreteIdIntro DiscreteU where
  jElim a a_tp C c c_tp :=
    embed.pb.lift
      ((discreteIdElimRight UId.{0, 4}).jElim a a_tp (C ≫ embed.mapTy) (c ≫ embed.mapTm)
        (by rw [Category.assoc c embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc c, c_tp, Category.assoc]))
      C
      (by rw [(discreteIdElimRight UId.{0, 4}).jElim_tp])
  jElim_comp {Γ Δ} σ {A} a a_tp C c c_tp := by
    apply embed.pb.hom_ext
    · have h := (discreteIdElimRight UId.{0, 4}).jElim_comp σ a a_tp (C ≫ embed.mapTy) (c ≫ embed.mapTm)
        (by rw [Category.assoc c embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc c, c_tp, Category.assoc])
      calc _ ≫ embed.mapTm
          = (discreteIdElimRight UId.{0, 4}).jElim (σ ≫ a) _
              ((discreteIdIntro.motiveSubst σ a a_tp rfl ≫ C) ≫ embed.mapTy) ((σ ≫ c) ≫ embed.mapTm) _ :=
            embed.pb.lift_fst ..
        _ = discreteIdIntro.motiveSubst σ a a_tp rfl ≫
              (discreteIdElimRight UId.{0, 4}).jElim a a_tp (C ≫ embed.mapTy) (c ≫ embed.mapTm) _ := by
            simpa only [Category.assoc] using h
        _ = (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ _) ≫ embed.mapTm :=
            ((Category.assoc ..).trans (by rw [embed.pb.lift_fst])).symm
    · calc _ ≫ DiscreteU.tp = discreteIdIntro.motiveSubst σ a a_tp rfl ≫ C := embed.pb.lift_snd ..
        _ = (discreteIdIntro.motiveSubst σ a a_tp rfl ≫ _) ≫ DiscreteU.tp := by
            rw [Category.assoc, embed.pb.lift_snd]
  jElim_tp a a_tp C c c_tp := embed.pb.lift_snd ..
  reflSubst_jElim a a_tp C c c_tp := by
    apply embed.pb.hom_ext
    · rw [Category.assoc, embed.pb.lift_fst, (discreteIdElimRight UId.{0, 4}).reflSubst_jElim]
    · rw [Category.assoc, embed.pb.lift_snd, c_tp]

/-- `PolymorphicIdElim` from `U0` into `DiscreteU`, delegating to `PolymorphicIdElim I U.{0, 4}`. -/
def discreteIdElimLeft {U0 : UnstructuredUniverse Ctx.{4}}
    {I : PolymorphicIdIntro U0 U0}
    (E : PolymorphicIdElim I U.{0, 4}) :
    PolymorphicIdElim I DiscreteU where
  jElim a a_tp C c c_tp :=
    embed.pb.lift
      (E.jElim a a_tp (C ≫ embed.mapTy) (c ≫ embed.mapTm)
        (by rw [Category.assoc c embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc c, c_tp, Category.assoc]))
      C
      (by rw [E.jElim_tp])
  jElim_comp {Γ Δ} σ {A} a a_tp C c c_tp := by
    apply embed.pb.hom_ext
    · have h := E.jElim_comp σ a a_tp (C ≫ embed.mapTy) (c ≫ embed.mapTm)
        (by rw [Category.assoc c embed.mapTm U.{0, 4}.tp, embed.pb.w, ← Category.assoc c, c_tp, Category.assoc])
      calc _ ≫ embed.mapTm
          = E.jElim (σ ≫ a) _ ((I.motiveSubst σ a a_tp rfl ≫ C) ≫ embed.mapTy) ((σ ≫ c) ≫ embed.mapTm) _ :=
            embed.pb.lift_fst ..
        _ = I.motiveSubst σ a a_tp rfl ≫ E.jElim a a_tp (C ≫ embed.mapTy) (c ≫ embed.mapTm) _ := by
            simpa only [Category.assoc] using h
        _ = (I.motiveSubst σ a a_tp rfl ≫ _) ≫ embed.mapTm :=
            ((Category.assoc ..).trans (by rw [embed.pb.lift_fst])).symm
    · calc _ ≫ DiscreteU.tp = I.motiveSubst σ a a_tp rfl ≫ C := embed.pb.lift_snd ..
        _ = (I.motiveSubst σ a a_tp rfl ≫ _) ≫ DiscreteU.tp := by
            rw [Category.assoc, embed.pb.lift_snd]
  jElim_tp a a_tp C c c_tp := embed.pb.lift_snd ..
  reflSubst_jElim a a_tp C c c_tp := by
    apply embed.pb.hom_ext
    · rw [Category.assoc, embed.pb.lift_fst, E.reflSubst_jElim]
    · rw [Category.assoc, embed.pb.lift_snd, c_tp]

instance : uHomSeq.IdSeq where
  idIntro
  | 0, _ => discreteIdIntro
  | 1, _ => UPath.polymorphicIdIntro
  | 2, _ => UPath.polymorphicIdIntro
  | 3, _ => UPath.polymorphicIdIntro
  | _ + 4, ilen => by simp [uHomSeq] at ilen; omega
  idElim
  | 0, 0, _, _ => discreteIdElimSelf
  | 0, 1, _, _ => discreteIdElimRight UId.{_, 4}
  | 0, 2, _, _ => discreteIdElimRight UId.{_, 4}
  | 0, 3, _, _ => discreteIdElimRight UId.{_, 4}
  | 1, 0, _, _ => discreteIdElimLeft UId.{_, 4}
  | 1, 1, _, _ => UId.{_, 4}
  | 1, 2, _, _ => UId.{_, 4}
  | 1, 3, _, _ => UId.{_, 4}
  | 2, 0, _, _ => discreteIdElimLeft UId.{_, 4}
  | 2, 1, _, _ => UId.{_, 4}
  | 2, 2, _, _ => UId.{_, 4}
  | 2, 3, _, _ => UId.{_, 4}
  | 3, 0, _, _ => discreteIdElimLeft UId.{_, 4}
  | 3, 1, _, _ => UId.{_, 4}
  | 3, 2, _, _ => UId.{_, 4}
  | 3, 3, _, _ => UId.{_, 4}
  | _, _ + 4, _, jlen => by simp [uHomSeq] at jlen; omega
  | _ + 4, _, ilen, _ => by simp [uHomSeq] at ilen; omega

end DiscreteId

end GroupoidModel.SetModel
