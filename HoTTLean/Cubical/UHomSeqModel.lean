module

public import HoTTLean.Cubical.Unstructured
public import HoTTLean.Cubical.UniverseFib

/-!
# Type-Former Sequences on `cubicalUHomSeq` (`PiSeq`, `SigSeq`, `FiniteSeq`, `NatSeq`)

Constructs the standard type-former sequences on the cumulative 4-level cubical universe
sequence `cubicalUHomSeq : UHomSeq cSet.{4}`:
1. **`PolymorphicSigma.ofMonomorphic`** and **`UHomSeq.SigSeq.ofMonomorphic`** (general categorical
   construction mirroring `PolymorphicPi.ofMonomorphic` / `PiSeq.ofMonomorphic`).
2. **`fibUAt_polySigma`** and **`fibUAt_polyPi`** on every level `fibUAt.{v, w}` (`v < w`),
   yielding instances **`cubicalSigSeq : cubicalUHomSeq.SigSeq`** and
   **`cubicalPiSeq : cubicalUHomSeq.PiSeq`**.
3. **`cubicalFiniteSeq : cubicalUHomSeq.FiniteSeq`**: discrete `PEmpty`, `PUnit`, `Bool` at level 0
   with large eliminators into all levels `j ∈ {0, 1, 2, 3}` and strict β/naturality laws.
4. **`cubicalNatSeq : cubicalUHomSeq.NatSeq`**: discrete `Nat` at level 0 with large eliminator
   into all levels `j ∈ {0, 1, 2, 3}` and strict `natRec_zero`, `natRec_succ`, `comp_natRec`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! ## 1. `PolymorphicSigma.ofMonomorphic` & `SigSeq.ofMonomorphic` -/

section PolySigmaMono

universe uCtx vCtx

variable {Ctx : Type uCtx} [Category.{vCtx} Ctx] [ChosenTerminal Ctx]

namespace PolySigmaOfMono

variable {U0 U1 U2 : UnstructuredUniverse Ctx} (S : PolymorphicSigma U2 U2 U2)
    (l0 : Hom U0 U2) (l1 : Hom U1 U2) {Γ : Ctx} {A : Γ ⟶ U0.Ty}
    (B : U0.ext A ⟶ U1.Ty)

abbrev B2 : U2.ext (A ≫ l0.mapTy) ⟶ U2.Ty :=
  (l0.extCompMapTyIsoExt A).hom ≫ B ≫ l1.mapTy

def Sig : Γ ⟶ U2.Ty := S.Sig (B2 l0 l1 B)

omit [ChosenTerminal Ctx] in
lemma sec_comp_iso_inv (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) :
    U2.sec (A ≫ l0.mapTy) (a ≫ l0.mapTm) (by rw [Category.assoc, l0.pb.w, ← Category.assoc, a_tp]) ≫
      (l0.extCompMapTyIsoExt A).hom = U0.sec A a a_tp := by
  apply (U0.disp_pullback A).hom_ext
  · apply l0.pb.hom_ext
    · simp [Hom.extCompMapTyIsoExt]
    · simp [Hom.extCompMapTyIsoExt, a_tp]
  · simp [Hom.extCompMapTyIsoExt]

def pair (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = U0.sec A a a_tp ≫ B) : Γ ⟶ U2.Tm :=
  S.pair (B2 l0 l1 B)
    (a ≫ l0.mapTm) (by rw [Category.assoc, l0.pb.w, ← Category.assoc, a_tp])
    (b ≫ l1.mapTm) (by
      rw [Category.assoc, l1.pb.w, ← Category.assoc, b_tp]
      dsimp only [B2]
      rw [← Category.assoc, ← Category.assoc, sec_comp_iso_inv l0 a a_tp, Category.assoc])

def fst (s : Γ ⟶ U2.Tm) (s_tp : s ≫ U2.tp = Sig S l0 l1 B) : Γ ⟶ U0.Tm :=
  l0.pb.lift (S.fst (B2 l0 l1 B) s s_tp) A (S.fst_tp ..)

def snd (s : Γ ⟶ U2.Tm) (s_tp : s ≫ U2.tp = Sig S l0 l1 B) : Γ ⟶ U1.Tm :=
  l1.pb.lift (S.snd (B2 l0 l1 B) s s_tp) (U0.sec A (fst S l0 l1 B s s_tp) (l0.pb.lift_snd ..) ≫ B)
    (by
      rw [S.snd_tp]
      dsimp only [B2]
      rw [← Category.assoc, ← Category.assoc]
      have hsec : U2.sec (A ≫ l0.mapTy) (S.fst (B2 l0 l1 B) s s_tp) (S.fst_tp ..) ≫
            (l0.extCompMapTyIsoExt A).hom =
          U0.sec A (fst S l0 l1 B s s_tp) (l0.pb.lift_snd ..) := by
        apply (U0.disp_pullback A).hom_ext
        · apply l0.pb.hom_ext
          · simp [Hom.extCompMapTyIsoExt, fst]
          · simp [Hom.extCompMapTyIsoExt, fst]
        · simp [Hom.extCompMapTyIsoExt]
      rw [hsec, Category.assoc])

end PolySigmaOfMono

/-- Construct `PolymorphicSigma U0 U1 U2` from a monomorphic `PolymorphicSigma U2 U2 U2`
    and universe morphisms `l0 : Hom U0 U2`, `l1 : Hom U1 U2`. -/
def polySigmaOfMonomorphic {U0 U1 U2 : UnstructuredUniverse Ctx}
    (S : PolymorphicSigma U2 U2 U2) (l0 : Hom U0 U2) (l1 : Hom U1 U2) :
    PolymorphicSigma U0 U1 U2 where
  Sig := PolySigmaOfMono.Sig S l0 l1
  Sig_comp σ A σA eq B := by
    dsimp [PolySigmaOfMono.Sig, PolySigmaOfMono.B2]
    rw [← S.Sig_comp _ _ (σA := σA ≫ l0.mapTy) (by simp [← eq])]
    simp only [← Category.assoc]
    rw [Hom.extCompMapTyIsoExt_hom_comp_substWk]
  pair := PolySigmaOfMono.pair S l0 l1
  pair_comp σ A σA eq B a a_tp b b_tp := by
    dsimp [PolySigmaOfMono.pair, PolySigmaOfMono.B2]
    rw [← S.pair_comp σ (σA := σA ≫ l0.mapTy) (by simp [← eq])]
    have hcomm :
        (((l0.extCompMapTyIsoExt σA).hom ≫ U0.substWk σ A σA eq) ≫ B) ≫ l1.mapTy =
        ((U2.substWk σ (A ≫ l0.mapTy) (σA ≫ l0.mapTy) (by simp [← eq]) ≫
          (l0.extCompMapTyIsoExt A).hom) ≫ B) ≫ l1.mapTy := by
      rw [Hom.extCompMapTyIsoExt_hom_comp_substWk]
    simp only [← Category.assoc] at hcomm ⊢
    generalize_proofs h1 h2 h3 h4
    revert h2 h4
    rw [hcomm]
    intro _ _; rfl
  pair_tp _ _ _ _ _ := S.pair_tp ..
  fst := PolySigmaOfMono.fst S l0 l1
  fst_tp _ _ _ := l0.pb.lift_snd ..
  snd := PolySigmaOfMono.snd S l0 l1
  snd_tp _ _ _ := l1.pb.lift_snd ..
  fst_pair B a a_tp b b_tp := by
    apply l0.pb.hom_ext
    · simp [PolySigmaOfMono.fst, PolySigmaOfMono.pair]
    · simp [PolySigmaOfMono.fst, a_tp]
  snd_pair B a a_tp b b_tp := by
    apply l1.pb.hom_ext
    · simp [PolySigmaOfMono.snd, PolySigmaOfMono.pair]
    · simp only [PolySigmaOfMono.snd, IsPullback.lift_snd, b_tp]
      congr 2
      apply l0.pb.hom_ext
      · simp [PolySigmaOfMono.fst, PolySigmaOfMono.pair]
      · simp [PolySigmaOfMono.fst, a_tp]
  pair_fst_snd B s s_tp := by
    dsimp only [PolySigmaOfMono.pair, PolySigmaOfMono.fst, PolySigmaOfMono.snd]
    simp only [IsPullback.lift_fst]
    exact S.pair_fst_snd (PolySigmaOfMono.B2 l0 l1 B) s s_tp

/-- Construct `UHomSeq.SigSeq s` from monomorphic `PolymorphicSigma s[i] s[i] s[i]` at each level. -/
@[instance_reducible]
def sigSeqOfMonomorphic (s : UHomSeq Ctx)
    (nmSig : (i : Nat) → (ilen : i < s.length + 1 := by get_elem_tactic) →
      s[i].PolymorphicSigma s[i] s[i]) : s.SigSeq where
  polySig i j _ _ := polySigmaOfMonomorphic (nmSig (max i j)) (s.homOfLe _ _) (s.homOfLe _ _)

end PolySigmaMono

/-! ## 2. Dependent Family Extraction, `PolymorphicSigma`, and `PolymorphicPi` on `fibUAt.{v, w}` -/

section FibUAtPiSig

universe v w

/-- Point of `(fibUAt.{v, w}.ext A).obj (op J)` associated to `γ : Γ.obj (op I)`, `σ : J ⟶ I`,
    and `a : (A.app (op I) γ).down.fam.fiber σ`. -/
def fibUAtExtPt {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty} {I J : CubeCat}
    (γ : Γ.obj (op I)) (σ : J ⟶ I) (a : (A.app (op I) γ).down.fam.fiber σ) :
    (fibUAt.{v, w}.ext A).obj (op J) :=
  ⟨Γ.map σ.op γ,
    cast (congrArg (fun X : FibFam.{v} J => X.fam.fiber (𝟙 J))
      (congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)).symm) a⟩

theorem fibUAtExtPt_id {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty} {I : CubeCat}
    (γ : Γ.obj (op I)) (a : (A.app (op I) γ).down.fam.fiber (𝟙 I)) :
    fibUAtExtPt (A := A) γ (𝟙 I) a = ⟨γ, a⟩ := by
  dsimp only [fibUAtExtPt]
  have hγ : Γ.map (𝟙 (op I)) γ = γ := ConcreteCategory.congr_hom (Γ.map_id (op I)) γ
  exact Sigma.ext hγ (cast_heq _ _)

theorem fibUAtExt_map_extPt {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty} {K J I : CubeCat}
    (γ : Γ.obj (op I)) (τ : K ⟶ J) (σ : J ⟶ I) (a : (A.app (op I) γ).down.fam.fiber σ) :
    (fibUAt.{v, w}.ext A).map τ.op (fibUAtExtPt (A := A) γ σ a) =
      fibUAtExtPt (A := A) γ (τ ≫ σ) ((A.app (op I) γ).down.fam.restr τ σ a) := by
  dsimp only [fibUAt, fibUAtExtPt]
  have hγ : Γ.map τ.op (Γ.map σ.op γ) = Γ.map (τ ≫ σ).op γ :=
    (ConcreteCategory.congr_hom (Γ.map_comp σ.op τ.op) γ).symm
  refine Sigma.ext hγ ?_
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hnat : (A.app (op J) (Γ.map σ.op γ)).down = (A.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
  have haux : ∀ (X : FibFam.{v} J) (hX : X = (A.app (op I) γ).down.pull σ),
      HEq (X.fam.restr τ (𝟙 J) (cast (congrArg (fun Y : FibFam.{v} J => Y.fam.fiber (𝟙 J)) hX.symm) a))
        ((A.app (op I) γ).down.fam.restr τ σ a) := by
    rintro _ rfl; rfl
  exact haux _ hnat

/-- Fiber of `B : fibUAt.ext A ⟶ fibUAt.Ty` at `(γ, σ, a)` as a `FibFam.{v} J`. -/
def fibUAtDepFibAt {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I)) (σ : J ⟶ I) (a : (A.app (op I) γ).down.fam.fiber σ) :
    FibFam.{v} J :=
  (B.app (op J) (fibUAtExtPt (A := A) γ σ a)).down

theorem fibUAtDepFibAt_pull {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    {K J I : CubeCat} (γ : Γ.obj (op I)) (τ : K ⟶ J) (σ : J ⟶ I)
    (a : (A.app (op I) γ).down.fam.fiber σ) :
    (fibUAtDepFibAt B γ σ a).pull τ =
      fibUAtDepFibAt B γ (τ ≫ σ) ((A.app (op I) γ).down.fam.restr τ σ a) := by
  dsimp only [fibUAtDepFibAt]
  have hnat : (B.app (op K) ((fibUAt.{v, w}.ext A).map τ.op (fibUAtExtPt (A := A) γ σ a))).down =
      (B.app (op J) (fibUAtExtPt (A := A) γ σ a)).down.pull τ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality τ.op) (fibUAtExtPt (A := A) γ σ a))
  rw [← hnat, fibUAtExt_map_extPt]

/-- Dependent Hofmann–Streicher family extracted from `B : fibUAt.ext A ⟶ fibUAt.Ty`. -/
def fibUAtDepHSFam {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) : DepHSFam.{v} (A.app (op I) γ).down.fam where
  fiber σ a := (fibUAtDepFibAt B γ σ a).fam.fiber (𝟙 _)
  restr τ σ a b :=
    cast (congrArg (fun X : FibFam.{v} _ => X.fam.fiber (𝟙 _)) (fibUAtDepFibAt_pull B γ τ σ a))
      ((fibUAtDepFibAt B γ σ a).fam.restr τ (𝟙 _) b)
  restr_id σ a b :=
    (cast_heq _ _).trans (heq_of_eq ((fibUAtDepFibAt B γ σ a).fam.restr_id (𝟙 _) b))
  restr_comp h f σ a b := by
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X : FibFam.{v} _) (hX : (fibUAtDepFibAt B γ σ a).pull f = X),
        HEq ((fibUAtDepFibAt B γ σ a).fam.restr (h ≫ f) (𝟙 _) b)
          (X.fam.restr h (𝟙 _)
            (cast (congrArg (fun Y : FibFam.{v} _ => Y.fam.fiber (𝟙 _)) hX)
              ((fibUAtDepFibAt B γ σ a).fam.restr f (𝟙 _) b))) := by
      rintro _ rfl
      exact heq_of_eq ((fibUAtDepFibAt B γ σ a).fam.restr_comp h f (𝟙 _) b)
    exact haux _ (fibUAtDepFibAt_pull B γ f σ a)

def fibUAtDepTubeToFibTube {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) {J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a : (A.app (op I) γ).down.fam.fiber g) (φ : Face J.dim)
    (u : DepTube (fibUAtDepHSFam B I γ) g a φ) :
    Tube (fibUAtDepFibAt B γ g a).fam (𝟙 (CubeCat.prod J CubeCat.one)) φ where
  val σ hσ :=
    cast (congrArg (fun X : FibFam.{v} _ => X.fam.fiber (𝟙 _)) (fibUAtDepFibAt_pull B γ σ g a).symm)
      (u.val σ hσ)
  nat h σ hσ := by
    refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X : FibFam.{v} _) (hX : (fibUAtDepFibAt B γ g a).pull σ = X)
        (x : X.fam.fiber (𝟙 _)),
        HEq ((fibUAtDepFibAt B γ g a).fam.restr h σ
          (cast (congrArg (fun Y : FibFam.{v} _ => Y.fam.fiber (𝟙 _)) hX.symm) x))
          (X.fam.restr h (𝟙 _) x) := by
      rintro _ rfl _; rfl
    refine (haux _ (fibUAtDepFibAt_pull B γ σ g a) (u.val σ hσ)).trans ?_
    exact (cast_heq _ _).symm.trans (u.nat h σ hσ)

def fibUAtDepCompStruct {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) : DepCompStruct (fibUAtDepHSFam B I γ) where
  comp {J} g a φ u b₀ hagree :=
    let u' := fibUAtDepTubeToFibTube B I γ g a φ u
    let b₀' : (fibUAtDepFibAt B γ g a).fam.fiber (CubeCat.face0 J ≫ 𝟙 (CubeCat.prod J CubeCat.one)) :=
      cast (congrArg (fun X : FibFam.{v} J => X.fam.fiber (𝟙 J)) (fibUAtDepFibAt_pull B γ (CubeCat.face0 J) g a).symm) b₀
    have hagree' : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        (fibUAtDepFibAt B γ g a).fam.restr σ (CubeCat.face0 J ≫ 𝟙 (CubeCat.prod J CubeCat.one)) b₀' =
          u'.at0.val σ hσ := fun {K} σ hσ => by
      refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have haux : ∀ (X : FibFam.{v} J) (hX : (fibUAtDepFibAt B γ g a).pull (CubeCat.face0 J) = X)
          (x : X.fam.fiber (𝟙 J)),
          HEq ((fibUAtDepFibAt B γ g a).fam.restr σ (CubeCat.face0 J)
            (cast (congrArg (fun Y : FibFam.{v} J => Y.fam.fiber (𝟙 J)) hX.symm) x))
            (X.fam.restr σ (𝟙 J) x) := by rintro _ rfl _; rfl
      refine (haux _ (fibUAtDepFibAt_pull B γ (CubeCat.face0 J) g a) b₀).trans ?_
      exact (cast_heq _ _).symm.trans (hagree σ hσ)
    cast (congrArg (fun X : FibFam.{v} J => X.fam.fiber (𝟙 J)) (fibUAtDepFibAt_pull B γ (CubeCat.face1 J) g a))
      ((fibUAtDepFibAt B γ g a).comp.comp (𝟙 (CubeCat.prod J CubeCat.one)) φ u' b₀' hagree')
  comp_face {J} g a φ u b₀ hagree {K} σ hσ := by
    dsimp only [fibUAtDepHSFam]
    refine (cast_heq _ _).trans ?_
    have haux : ∀ (X : FibFam.{v} J) (hX : (fibUAtDepFibAt B γ g a).pull (CubeCat.face1 J) = X)
        (x : (fibUAtDepFibAt B γ g a).fam.fiber (CubeCat.face1 J)),
        HEq (X.fam.restr σ (𝟙 J)
          (cast (congrArg (fun Y : FibFam.{v} J => Y.fam.fiber (𝟙 J)) hX) x))
          ((fibUAtDepFibAt B γ g a).fam.restr σ (CubeCat.face1 J) x) := by rintro _ rfl _; rfl
    refine (haux _ (fibUAtDepFibAt_pull B γ (CubeCat.face1 J) g a) _).trans ?_
    refine (heq_of_eq ((fibUAtDepFibAt B γ g a).comp.comp_face (𝟙 (CubeCat.prod J CubeCat.one)) φ _ _ _ σ hσ)).trans ?_
    exact cast_heq _ _
  comp_natural {K J} f g a φ u b₀ hagree b₀' hb₀' hagree' := by
    dsimp only [fibUAtDepHSFam]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X : FibFam.{v} J) (hX : (fibUAtDepFibAt B γ g a).pull (CubeCat.face1 J) = X)
        (x : (fibUAtDepFibAt B γ g a).fam.fiber (CubeCat.face1 J)),
        HEq (X.fam.restr f (𝟙 J)
          (cast (congrArg (fun Y : FibFam.{v} J => Y.fam.fiber (𝟙 J)) hX) x))
          ((fibUAtDepFibAt B γ g a).fam.restr f (CubeCat.face1 J) x) := by rintro _ rfl _; rfl
    refine (haux _ (fibUAtDepFibAt_pull B γ (CubeCat.face1 J) g a) _).trans ?_
    refine ((fibUAtDepFibAt B γ g a).comp.comp_natural f (𝟙 (CubeCat.prod J CubeCat.one)) φ _ _ _).trans ?_
    have hpull : (fibUAtDepFibAt B γ g a).pull (cubeLift f) =
        fibUAtDepFibAt B γ (cubeLift f ≫ g) ((A.app (op I) γ).down.fam.restr (cubeLift f) g a) :=
      fibUAtDepFibAt_pull B γ (cubeLift f) g a
    have hcomp_eq : ∀ (X : FibFam.{v} (CubeCat.prod K CubeCat.one))
        (hX : (fibUAtDepFibAt B γ g a).pull (cubeLift f) = X)
        (t₁ : Tube ((fibUAtDepFibAt B γ g a).pull (cubeLift f)).fam (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst f φ))
        (t₂ : Tube X.fam (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst f φ))
        (ht : ∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
          (hσ : (Face.subst (CubeCat.wk K) (Face.subst f φ)).holds σ), HEq (t₁.val σ hσ) (t₂.val σ hσ))
        (x₁ : ((fibUAtDepFibAt B γ g a).pull (cubeLift f)).fam.fiber (CubeCat.face0 K ≫ 𝟙 _))
        (x₂ : X.fam.fiber (CubeCat.face0 K ≫ 𝟙 _)) (hx : HEq x₁ x₂) h₁ h₂,
        HEq (((fibUAtDepFibAt B γ g a).pull (cubeLift f)).comp.comp (𝟙 _) (Face.subst f φ) t₁ x₁ h₁)
          (X.comp.comp (𝟙 _) (Face.subst f φ) t₂ x₂ h₂) := by
      rintro _ rfl t₁ t₂ ht x₁ x₂ hx _ _
      have ht' : t₁ = t₂ := PartialElem.ext fun σ hσ => eq_of_heq (ht σ hσ)
      cases ht'; cases eq_of_heq hx; rfl
    change HEq (((fibUAtDepFibAt B γ g a).pull (cubeLift f)).comp.comp (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst f φ)
      ⟨(Tube.pull f (fibUAtDepTubeToFibTube B I γ g a φ u)).val, (Tube.pull f (fibUAtDepTubeToFibTube B I γ g a φ u)).nat⟩ _ _) _
    refine hcomp_eq _ hpull _ _ ?_ _ _ ?_ _ _
    · intro L σ hσ
      dsimp only [Tube.pull, fibUAtDepTubeToFibTube, DepTube.pull]
      exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    · refine (cast_heq _ _).trans ?_
      have haux0 : ∀ (X : FibFam.{v} J) (hX : (fibUAtDepFibAt B γ g a).pull (CubeCat.face0 J) = X)
          (x : X.fam.fiber (𝟙 J)),
          HEq ((fibUAtDepFibAt B γ g a).fam.restr f (CubeCat.face0 J)
            (cast (congrArg (fun Y : FibFam.{v} J => Y.fam.fiber (𝟙 J)) hX.symm) x))
            (X.fam.restr f (𝟙 J) x) := by rintro _ rfl _; rfl
      refine (haux0 _ (fibUAtDepFibAt_pull B γ (CubeCat.face0 J) g a) b₀).trans ?_
      exact (cast_heq _ _).symm.trans (hb₀'.symm.trans (cast_heq _ _).symm)

/-- The dependent fibrant family `DepFibFam (A.app (op I) γ).down` extracted from `B : fibUAt.ext A ⟶ fibUAt.Ty`. -/
def fibUAtDepFibFam {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) : DepFibFam.{v} (A.app (op I) γ).down where
  fam := fibUAtDepHSFam B I γ
  comp := fibUAtDepCompStruct B I γ

theorem fibUAtDepFibAt_context_pull {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    {K J I : CubeCat} (f : J ⟶ I) (γ : Γ.obj (op I)) (σ : K ⟶ J)
    (a₁ : (A.app (op J) (Γ.map f.op γ)).down.fam.fiber σ)
    (a₂ : ((A.app (op I) γ).down.pull f).fam.fiber σ) (ha : HEq a₁ a₂) :
    fibUAtDepFibAt B (Γ.map f.op γ) σ a₁ = fibUAtDepFibAt B γ (σ ≫ f) a₂ := by
  dsimp only [fibUAtDepFibAt]
  congr 2
  dsimp only [fibUAtExtPt]
  have hγ : Γ.map σ.op (Γ.map f.op γ) = Γ.map (σ ≫ f).op γ :=
    (ConcreteCategory.congr_hom (Γ.map_comp f.op σ.op) γ).symm
  exact Sigma.ext hγ ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))

theorem fibUAtDepFibFam_pull {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    {J I : CubeCat} (f : J ⟶ I) (γ : Γ.obj (op I)) :
    HEq (fibUAtDepFibFam B J (Γ.map f.op γ)) ((fibUAtDepFibFam B I γ).pull f) := by
  have hAnat : (A.app (op J) (Γ.map f.op γ)).down = (A.app (op I) γ).down.pull f :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f.op) γ)
  refine depFibFam_heq hAnat
    (fun g a₁ a₂ ha => congrArg (fun X : FibFam.{v} _ => X.fam.fiber (𝟙 _))
      (fibUAtDepFibAt_context_pull B f γ g a₁ a₂ ha)) ?_ ?_
  · intro K L h g a₁ a₂ ha b₁ b₂ hb
    dsimp only [fibUAtDepFibFam, DepFibFam.pull, DepHSFam.pull, fibUAtDepHSFam]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hX : fibUAtDepFibAt B (Γ.map f.op γ) g a₁ = fibUAtDepFibAt B γ (g ≫ f) a₂ :=
      fibUAtDepFibAt_context_pull B f γ g a₁ a₂ ha
    have haux : ∀ (X₁ X₂ : FibFam.{v} L) (_ : X₁ = X₂) (x₁ : X₁.fam.fiber (𝟙 L)) (x₂ : X₂.fam.fiber (𝟙 L)),
        HEq x₁ x₂ → HEq (X₁.fam.restr h (𝟙 L) x₁) (X₂.fam.restr h (𝟙 L) x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux _ _ hX b₁ b₂ hb
  · intro L g a₁ a₂ ha φ u₁ u₂ hu b₁ b₂ hb h₁ h₂
    dsimp only [fibUAtDepFibFam, DepFibFam.pull, fibUAtDepCompStruct]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hX : fibUAtDepFibAt B (Γ.map f.op γ) g a₁ = fibUAtDepFibAt B γ (g ≫ f) a₂ :=
      fibUAtDepFibAt_context_pull B f γ g a₁ a₂ ha
    have haux : ∀ (X₁ X₂ : FibFam.{v} (CubeCat.prod L CubeCat.one)) (_ : X₁ = X₂)
        (t₁ : Tube X₁.fam (𝟙 _) φ) (t₂ : Tube X₂.fam (𝟙 _) φ)
        (_ : ∀ {M} (σ : M ⟶ CubeCat.prod L CubeCat.one) (hσ : (Face.subst (CubeCat.wk L) φ).holds σ),
          HEq (t₁.val σ hσ) (t₂.val σ hσ))
        (x₁ : X₁.fam.fiber (CubeCat.face0 L ≫ 𝟙 _)) (x₂ : X₂.fam.fiber (CubeCat.face0 L ≫ 𝟙 _))
        (_ : HEq x₁ x₂) h₁' h₂',
        HEq (X₁.comp.comp (𝟙 _) φ t₁ x₁ h₁') (X₂.comp.comp (𝟙 _) φ t₂ x₂ h₂') := by
      rintro _ _ rfl t₁ t₂ ht x₁ x₂ hx _ _
      have ht' : t₁ = t₂ := PartialElem.ext fun σ hσ => eq_of_heq (ht σ hσ)
      cases ht'; cases eq_of_heq hx; rfl
    refine haux _ _ hX _ _ ?_ _ _ ((cast_heq _ _).trans (hb.trans (cast_heq _ _).symm)) _ _
    intro M σ hσ
    dsimp only [fibUAtDepTubeToFibTube]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hAeq : (A.app (op J) (Γ.map f.op γ)).down = (A.app (op I) γ).down.pull f :=
      congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f.op) γ)
    have hu_val : ∀ (A₁ A₂ : FibFam.{v} J) (_ : A₁ = A₂)
        (D₁ : DepHSFam.{v} A₁.fam) (D₂ : DepHSFam.{v} A₂.fam)
        (_ : ∀ {P} (τ : P ⟶ J) (x₁ : A₁.fam.fiber τ) (x₂ : A₂.fam.fiber τ), HEq x₁ x₂ → D₁.fiber τ x₁ = D₂.fiber τ x₂)
        (_ : ∀ {Q P} (r : Q ⟶ P) (τ : P ⟶ J) {x₁ : A₁.fam.fiber τ} {x₂ : A₂.fam.fiber τ} (_ : HEq x₁ x₂)
          (y₁ : D₁.fiber τ x₁) (y₂ : D₂.fiber τ x₂), HEq y₁ y₂ → HEq (D₁.restr r τ y₁) (D₂.restr r τ y₂))
        (x₁ : A₁.fam.fiber g) (x₂ : A₂.fam.fiber g) (_ : HEq x₁ x₂)
        (v₁ : DepTube D₁ g x₁ φ) (v₂ : DepTube D₂ g x₂ φ) (_ : HEq v₁ v₂),
        HEq (v₁.val σ hσ) (v₂.val σ hσ) := by
      rintro _ _ rfl D₁ D₂ hf hr _ _ hx v₁ v₂ hv
      have hD : D₁ = D₂ := depHSFam_ext (fun τ x => hf τ x x HEq.rfl) (fun {_ _} r τ {_} y₁ y₂ hy => hr r τ HEq.rfl y₁ y₂ hy)
      subst hD; cases eq_of_heq hx; cases eq_of_heq hv; rfl
    exact hu_val _ _ hAeq _ _
      (fun τ x₁ x₂ hx => congrArg (fun X : FibFam.{v} _ => X.fam.fiber (𝟙 _))
        (fibUAtDepFibAt_context_pull B f γ τ x₁ x₂ hx))
      (fun {_ _} r τ {_ _} hx y₁ y₂ hy => by
        dsimp only [fibUAtDepHSFam, DepHSFam.pull]
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hX' := fibUAtDepFibAt_context_pull B f γ τ _ _ hx
        have haux' : ∀ (X₁ X₂ : FibFam.{v} _) (_ : X₁ = X₂) (z₁ : X₁.fam.fiber (𝟙 _)) (z₂ : X₂.fam.fiber (𝟙 _)),
            HEq z₁ z₂ → HEq (X₁.fam.restr r (𝟙 _) z₁) (X₂.fam.restr r (𝟙 _) z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        exact haux' _ _ hX' y₁ y₂ hy)
      a₁ a₂ ha u₁ ⟨u₂.val, u₂.nat⟩ hu

theorem fibUAtDepFibAt_substWk {Γ Δ : cSet.{max (v + 1) w}} (σ : Δ ⟶ Γ)
    {A : Γ ⟶ fibUAt.{v, w}.Ty} {σA : Δ ⟶ fibUAt.{v, w}.Ty} (eq : σ ≫ A = σA)
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    {J I : CubeCat} (δ : Δ.obj (op I)) (τ : J ⟶ I)
    (a₁ : (σA.app (op I) δ).down.fam.fiber τ)
    (a₂ : (A.app (op I) (σ.app (op I) δ)).down.fam.fiber τ) (ha : HEq a₁ a₂) :
    fibUAtDepFibAt (fibUAt.{v, w}.substWk σ A σA eq ≫ B) δ τ a₁ =
      fibUAtDepFibAt B (σ.app (op I) δ) τ a₂ := by
  dsimp only [fibUAtDepFibAt, NatTrans.comp_app, types_comp_apply]
  congr 2
  have hdisp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{v, w}.substWk_disp σ A σA eq) (op J)) (fibUAtExtPt (A := σA) δ τ a₁)
  have hvar := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{v, w}.substWk_var σ A σA eq) (op J)) (fibUAtExtPt (A := σA) δ τ a₁)
  have hnatσ : σ.app (op J) (Δ.map τ.op δ) = Γ.map τ.op (σ.app (op I) δ) :=
    ConcreteCategory.congr_hom (σ.naturality τ.op) δ
  refine Sigma.ext (hdisp.trans hnatσ) ?_
  have hvar' := congrArg ULift.down hvar
  have hsnd : ∀ {p q : Σ X : FibFam.{v} J, X.fam.fiber (𝟙 J)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  exact (hsnd hvar').trans ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))

theorem fibUAtDepFibFam_substWk {Γ Δ : cSet.{max (v + 1) w}} (σ : Δ ⟶ Γ)
    {A : Γ ⟶ fibUAt.{v, w}.Ty} {σA : Δ ⟶ fibUAt.{v, w}.Ty} (eq : σ ≫ A = σA)
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty) (I : CubeCat) (δ : Δ.obj (op I)) :
    HEq (fibUAtDepFibFam (fibUAt.{v, w}.substWk σ A σA eq ≫ B) I δ)
        (fibUAtDepFibFam B I (σ.app (op I) δ)) := by
  have hA : (σA.app (op I) δ).down = (A.app (op I) (σ.app (op I) δ)).down := by
    rw [← eq]; rfl
  refine depFibFam_heq hA
    (fun τ a₁ a₂ ha => congrArg (fun X : FibFam.{v} _ => X.fam.fiber (𝟙 _))
      (fibUAtDepFibAt_substWk σ eq B δ τ a₁ a₂ ha)) ?_ ?_
  · intro K L h τ a₁ a₂ ha b₁ b₂ hb
    dsimp only [fibUAtDepFibFam, fibUAtDepHSFam]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hX := fibUAtDepFibAt_substWk σ eq B δ τ a₁ a₂ ha
    have haux : ∀ (X₁ X₂ : FibFam.{v} L) (_ : X₁ = X₂) (x₁ : X₁.fam.fiber (𝟙 L)) (x₂ : X₂.fam.fiber (𝟙 L)),
        HEq x₁ x₂ → HEq (X₁.fam.restr h (𝟙 L) x₁) (X₂.fam.restr h (𝟙 L) x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux _ _ hX b₁ b₂ hb
  · intro L g a₁ a₂ ha φ u₁ u₂ hu b₁ b₂ hb h₁ h₂
    dsimp only [fibUAtDepFibFam, fibUAtDepCompStruct]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hX := fibUAtDepFibAt_substWk σ eq B δ g a₁ a₂ ha
    have haux : ∀ (X₁ X₂ : FibFam.{v} (CubeCat.prod L CubeCat.one)) (_ : X₁ = X₂)
        (t₁ : Tube X₁.fam (𝟙 _) φ) (t₂ : Tube X₂.fam (𝟙 _) φ)
        (_ : ∀ {M} (ρ : M ⟶ CubeCat.prod L CubeCat.one) (hρ : (Face.subst (CubeCat.wk L) φ).holds ρ),
          HEq (t₁.val ρ hρ) (t₂.val ρ hρ))
        (x₁ : X₁.fam.fiber (CubeCat.face0 L ≫ 𝟙 _)) (x₂ : X₂.fam.fiber (CubeCat.face0 L ≫ 𝟙 _))
        (_ : HEq x₁ x₂) h₁' h₂',
        HEq (X₁.comp.comp (𝟙 _) φ t₁ x₁ h₁') (X₂.comp.comp (𝟙 _) φ t₂ x₂ h₂') := by
      rintro _ _ rfl t₁ t₂ ht x₁ x₂ hx _ _
      have ht' : t₁ = t₂ := PartialElem.ext fun ρ hρ => eq_of_heq (ht ρ hρ)
      cases ht'; cases eq_of_heq hx; rfl
    refine haux _ _ hX _ _ ?_ _ _ ((cast_heq _ _).trans (hb.trans (cast_heq _ _).symm)) _ _
    intro M ρ hρ
    dsimp only [fibUAtDepTubeToFibTube]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hu_val : ∀ (A₁ A₂ : FibFam.{v} I) (_ : A₁ = A₂)
        (D₁ : DepHSFam.{v} A₁.fam) (D₂ : DepHSFam.{v} A₂.fam)
        (_ : ∀ {P} (τ : P ⟶ I) (x₁ : A₁.fam.fiber τ) (x₂ : A₂.fam.fiber τ), HEq x₁ x₂ → D₁.fiber τ x₁ = D₂.fiber τ x₂)
        (_ : ∀ {Q P} (r : Q ⟶ P) (τ : P ⟶ I) {x₁ : A₁.fam.fiber τ} {x₂ : A₂.fam.fiber τ} (_ : HEq x₁ x₂)
          (y₁ : D₁.fiber τ x₁) (y₂ : D₂.fiber τ x₂), HEq y₁ y₂ → HEq (D₁.restr r τ y₁) (D₂.restr r τ y₂))
        (x₁ : A₁.fam.fiber g) (x₂ : A₂.fam.fiber g) (_ : HEq x₁ x₂)
        (v₁ : DepTube D₁ g x₁ φ) (v₂ : DepTube D₂ g x₂ φ) (_ : HEq v₁ v₂),
        HEq (v₁.val ρ hρ) (v₂.val ρ hρ) := by
      rintro _ _ rfl D₁ D₂ hf hr _ _ hx v₁ v₂ hv
      have hD : D₁ = D₂ := depHSFam_ext (fun τ x => hf τ x x HEq.rfl) (fun {_ _} r τ {_} y₁ y₂ hy => hr r τ HEq.rfl y₁ y₂ hy)
      subst hD; cases eq_of_heq hx; cases eq_of_heq hv; rfl
    exact hu_val _ _ hA _ _
      (fun τ x₁ x₂ hx => congrArg (fun X : FibFam.{v} _ => X.fam.fiber (𝟙 _))
        (fibUAtDepFibAt_substWk σ eq B δ τ x₁ x₂ hx))
      (fun {_ _} r τ {_ _} hx y₁ y₂ hy => by
        dsimp only [fibUAtDepHSFam]
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hX' := fibUAtDepFibAt_substWk σ eq B δ τ _ _ hx
        have haux' : ∀ (X₁ X₂ : FibFam.{v} _) (_ : X₁ = X₂) (z₁ : X₁.fam.fiber (𝟙 _)) (z₂ : X₂.fam.fiber (𝟙 _)),
            HEq z₁ z₂ → HEq (X₁.fam.restr r (𝟙 _) z₁) (X₂.fam.restr r (𝟙 _) z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        exact haux' _ _ hX' y₁ y₂ hy)
      a₁ a₂ ha u₁ u₂ hu

/-! ### 2a. `PolymorphicSigma` on `fibUAt.{v, w}` -/

def fibUAtSig {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty) : Γ ⟶ fibUAt.{v, w}.Ty where
  app I := TypeCat.ofHom fun γ =>
    ULift.up (fibSigmaFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    exact (fibSigmaFam_congr (congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ))
      (fibUAtDepFibFam_pull B f.unop γ)).trans (fibSigmaFam_pull f.unop _ _).symm

theorem fibUAtSig_comp {Γ Δ : cSet.{max (v + 1) w}} (σ : Δ ⟶ Γ) (A : Γ ⟶ fibUAt.{v, w}.Ty)
    {σA : Δ ⟶ fibUAt.{v, w}.Ty} (eq : σ ≫ A = σA) (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty) :
    fibUAtSig (fibUAt.{v, w}.substWk σ A σA eq ≫ B) = σ ≫ fibUAtSig B := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ
  apply congrArg ULift.up
  have hA : (σA.app I δ).down = (A.app I (σ.app I δ)).down := by rw [← eq]; rfl
  exact fibSigmaFam_congr hA (fibUAtDepFibFam_substWk σ eq B I.unop δ)

def fibUAtSigAssoc {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty) :
    fibUAt.{v, w}.ext B ≅ fibUAt.{v, w}.ext (fibUAtSig B) where
  hom :=
    { app := fun I => TypeCat.ofHom fun ⟨⟨γ, a⟩, b⟩ =>
        ⟨γ, ⟨a, cast (congrArg (fun p => (B.app I p).down.fam.fiber (𝟙 I.unop))
          (fibUAtExtPt_id (A := A) γ a).symm) b⟩⟩
      naturality := fun I J f => by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨γ, a⟩, b⟩
        refine Sigma.ext rfl ?_
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have hA : (A.app J (Γ.map f γ)).down = (A.app I γ).down.pull f.unop :=
          congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ)
        have hB : HEq (fibUAtDepFibFam B J.unop (Γ.map f γ)) ((fibUAtDepFibFam B I.unop γ).pull f.unop) :=
          fibUAtDepFibFam_pull B f.unop γ
        have hpair : ∀ (A₁ A₂ : FibFam.{v} J.unop) (_ : A₁ = A₂)
            (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
            (a₁ : A₁.fam.fiber (𝟙 J.unop)) (a₂ : A₂.fam.fiber (𝟙 J.unop)) (_ : HEq a₁ a₂)
            (b₁ : B₁.fam.fiber (𝟙 J.unop) a₁) (b₂ : B₂.fam.fiber (𝟙 J.unop) a₂) (_ : HEq b₁ b₂),
            HEq (⟨a₁, b₁⟩ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 J.unop))
                (⟨a₂, b₂⟩ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 J.unop)) := by
          rintro _ _ rfl _ _ hB' _ _ ha _ _ hb
          cases eq_of_heq hB'; cases eq_of_heq ha; cases eq_of_heq hb; rfl
        refine hpair _ _ hA _ _ hB _ _ (cast_heq _ _) _ _ ?_
        refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        dsimp only [fibUAtDepFibFam, DepFibFam.pull, DepHSFam.pull, fibUAtDepHSFam]
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have haux : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj I) (_ : p₁ = p₂)
            (x₁ : (B.app I p₁).down.fam.fiber (𝟙 I.unop)) (x₂ : (B.app I p₂).down.fam.fiber (𝟙 I.unop)),
            HEq x₁ x₂ → HEq ((B.app I p₁).down.fam.restr f.unop (𝟙 I.unop) x₁)
              ((B.app I p₂).down.fam.restr f.unop (𝟙 I.unop) x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (fibUAtExtPt_id (A := A) γ a).symm _ _ (cast_heq _ _).symm }
  inv :=
    { app := fun I => TypeCat.ofHom fun ⟨γ, ⟨a, b⟩⟩ =>
        ⟨⟨γ, a⟩, cast (congrArg (fun p => (B.app I p).down.fam.fiber (𝟙 I.unop))
          (fibUAtExtPt_id (A := A) γ a)) b⟩
      naturality := fun I J f => by
        apply ConcreteCategory.hom_ext; rintro ⟨γ, ⟨a, b⟩⟩
        have h1 : (⟨Γ.map f γ, (cast (congrArg (fun X : FibFam.{v} J.unop => X.fam.fiber (𝟙 J.unop))
              (congrArg ULift.down (ConcreteCategory.congr_hom ((fibUAtSig B).naturality f) γ)).symm)
              ((fibSigmaFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ)).fam.restr f.unop (𝟙 I.unop) ⟨a, b⟩)).1⟩ :
              (fibUAt.{v, w}.ext A).obj J) = (fibUAt.{v, w}.ext A).map f ⟨γ, a⟩ := by
          refine Sigma.ext rfl ?_
          have hA : (A.app J (Γ.map f γ)).down = (A.app I γ).down.pull f.unop :=
            congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ)
          have hB := fibUAtDepFibFam_pull B f.unop γ
          have hfst : ∀ (A₁ A₂ : FibFam.{v} J.unop) (_ : A₁ = A₂)
              (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
              (x₁ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 J.unop))
              (x₂ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 J.unop)),
              HEq x₁ x₂ → HEq x₁.1 x₂.1 := by
            rintro _ _ rfl _ _ hB' _ _ hx
            cases eq_of_heq hB'; cases eq_of_heq hx; rfl
          exact (hfst _ _ hA _ _ hB _ _ (cast_heq _ _)).trans (cast_heq _ _).symm
        refine Sigma.ext h1 ?_
        refine (cast_heq _ _).trans ?_
        have hA : (A.app J (Γ.map f γ)).down = (A.app I γ).down.pull f.unop :=
          congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ)
        have hB := fibUAtDepFibFam_pull B f.unop γ
        have hsnd : ∀ (A₁ A₂ : FibFam.{v} J.unop) (_ : A₁ = A₂)
            (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
            (x₁ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 J.unop))
            (x₂ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 J.unop)),
            HEq x₁ x₂ → HEq x₁.2 x₂.2 := by
          rintro _ _ rfl _ _ hB' _ _ hx
          cases eq_of_heq hB'; cases eq_of_heq hx; rfl
        refine (hsnd _ _ hA _ _ hB _ _ (cast_heq _ _)).trans ?_
        dsimp only [fibSigmaFam, pshSigmaFam, fibUAtDepFibFam, DepFibFam.pull, DepHSFam.pull, fibUAtDepHSFam]
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have haux : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj I) (_ : p₁ = p₂)
            (x₁ : (B.app I p₁).down.fam.fiber (𝟙 I.unop)) (x₂ : (B.app I p₂).down.fam.fiber (𝟙 I.unop)),
            HEq x₁ x₂ → HEq ((B.app I p₁).down.fam.restr f.unop (𝟙 I.unop) x₁)
              ((B.app I p₂).down.fam.restr f.unop (𝟙 I.unop) x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (fibUAtExtPt_id (A := A) γ a) _ _ (cast_heq _ _).symm }
  hom_inv_id := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; rintro ⟨⟨γ, a⟩, b⟩
    exact Sigma.ext rfl ((cast_heq _ _).trans (cast_heq _ _))
  inv_hom_id := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; rintro ⟨γ, ⟨a, b⟩⟩
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl ((cast_heq _ _).trans (cast_heq _ _))))

/-- `PolymorphicSigma` structure on `fibUAt.{v, w}`! -/
def fibUAt_polySigma : PolymorphicSigma fibUAt.{v, w} fibUAt.{v, w} fibUAt.{v, w} :=
  PolymorphicSigma.mk'
    (fun B => fibUAtSig B)
    (fun σ A _ eq B => fibUAtSig_comp σ A eq B)
    (fun B => fibUAtSigAssoc B)
    (fun {Γ Δ} σ {A σA} eq B => by
      apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; rintro ⟨⟨δ, a⟩, b⟩
      have hdisp_B := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_disp (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl) I) ⟨⟨δ, a⟩, b⟩
      have hvar_B := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_var (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl) I) ⟨⟨δ, a⟩, b⟩
      have hdisp_A := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_disp σ A σA eq) I) ⟨δ, a⟩
      have hvar_A := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_var σ A σA eq) I) ⟨δ, a⟩
      have hdisp_S := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_disp σ (fibUAtSig B) (fibUAtSig (fibUAt.{v, w}.substWk σ A σA eq ≫ B)) (fibUAtSig_comp σ A eq B).symm) I)
        ⟨δ, ⟨a, cast (congrArg (fun p => ((fibUAt.{v, w}.substWk σ A σA eq ≫ B).app I p).down.fam.fiber (𝟙 I.unop))
          (fibUAtExtPt_id (A := σA) δ a).symm) b⟩⟩
      have hvar_S := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_var σ (fibUAtSig B) (fibUAtSig (fibUAt.{v, w}.substWk σ A σA eq ≫ B)) (fibUAtSig_comp σ A eq B).symm) I)
        ⟨δ, ⟨a, cast (congrArg (fun p => ((fibUAt.{v, w}.substWk σ A σA eq ≫ B).app I p).down.fam.fiber (𝟙 I.unop))
          (fibUAtExtPt_id (A := σA) δ a).symm) b⟩⟩
      have h1_rhs : ((fibUAt.{v, w}.substWk (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.1 = σ.app I δ := by
        dsimp only [NatTrans.comp_app, types_comp_apply] at hdisp_B hdisp_A
        have h := congrArg Sigma.fst hdisp_B
        exact h.trans hdisp_A
      refine Sigma.ext (hdisp_S.trans h1_rhs.symm) ?_
      have hsnd : ∀ {p q : Σ X : FibFam.{v} I.unop, X.fam.fiber (𝟙 I.unop)}, p = q → HEq p.2 q.2 := by
        rintro _ _ rfl; rfl
      refine (hsnd (congrArg ULift.down hvar_S)).trans ?_
      have hA : (σA.app I δ).down = (A.app I (σ.app I δ)).down := by rw [← eq]; rfl
      have hB := fibUAtDepFibFam_substWk σ eq B I.unop δ
      have hpair : ∀ (A₁ A₂ : FibFam.{v} I.unop) (_ : A₁ = A₂)
          (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
          (a₁ : A₁.fam.fiber (𝟙 I.unop)) (a₂ : A₂.fam.fiber (𝟙 I.unop)) (_ : HEq a₁ a₂)
          (b₁ : B₁.fam.fiber (𝟙 I.unop) a₁) (b₂ : B₂.fam.fiber (𝟙 I.unop) a₂) (_ : HEq b₁ b₂),
          HEq (⟨a₁, b₁⟩ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 I.unop))
              (⟨a₂, b₂⟩ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 I.unop)) := by
        rintro _ _ rfl _ _ hB' _ _ ha _ _ hb
        cases eq_of_heq hB'; cases eq_of_heq ha; cases eq_of_heq hb; rfl
      have ha_eq : HEq a ((fibUAt.{v, w}.substWk (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.2 := by
        have h : ((fibUAt.{v, w}.substWk (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1 =
            (fibUAt.{v, w}.substWk σ A σA eq).app I ⟨δ, a⟩ := hdisp_B
        have h2 : HEq ((fibUAt.{v, w}.substWk (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.2
            ((fibUAt.{v, w}.substWk σ A σA eq).app I ⟨δ, a⟩).2 := by
          rw [h]
        exact (hsnd (congrArg ULift.down hvar_A)).symm.trans h2.symm
      have hb_eq : HEq b ((fibUAt.{v, w}.substWk (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).2 :=
        (hsnd (congrArg ULift.down hvar_B)).symm
      have hA_eq2 : (A.app I (σ.app I δ)).down =
          (A.app I ((fibUAt.{v, w}.substWk (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.1).down := by
        rw [h1_rhs]
      have hB_eq2 : HEq (fibUAtDepFibFam B I.unop (σ.app I δ))
          (fibUAtDepFibFam B I.unop ((fibUAt.{v, w}.substWk (fibUAt.{v, w}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.1) := by
        rw [h1_rhs]
      exact hpair _ _ (hA.trans hA_eq2) _ _ (hB.trans hB_eq2) _ _ ha_eq _ _
        ((cast_heq _ _).trans (hb_eq.trans (cast_heq _ _).symm)))
    (fun _ => by ext; rfl)

/-! ### 2b. `PolymorphicPi` on `fibUAt.{v, w}` -/

def fibUAtPi {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty) : Γ ⟶ fibUAt.{v, w}.Ty where
  app I := TypeCat.ofHom fun γ =>
    ULift.up (fibPiFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    exact (fibPiFam_congr (congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ))
      (fibUAtDepFibFam_pull B f.unop γ)).trans (fibPiFam_pull f.unop _ _).symm

theorem fibUAtPi_comp {Γ Δ : cSet.{max (v + 1) w}} (σ : Δ ⟶ Γ) (A : Γ ⟶ fibUAt.{v, w}.Ty)
    {σA : Δ ⟶ fibUAt.{v, w}.Ty} (eq : σ ≫ A = σA) (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty) :
    fibUAtPi (fibUAt.{v, w}.substWk σ A σA eq ≫ B) = σ ≫ fibUAtPi B := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ
  apply congrArg ULift.up
  have hA : (σA.app I δ).down = (A.app I (σ.app I δ)).down := by rw [← eq]; rfl
  exact fibPiFam_congr hA (fibUAtDepFibFam_substWk σ eq B I.unop δ)

def fibUAtLam {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    (b : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Tm) (b_tp : b ≫ fibUAt.{v, w}.tp = B) :
    Γ ⟶ fibUAt.{v, w}.Tm where
  app I := TypeCat.ofHom fun γ =>
    ULift.up ⟨fibPiFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ),
      ⟨fun {K} σ a =>
        cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b_tp (op K))
            (fibUAtExtPt (A := A) γ σ a))))
          (b.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.2,
      fun {L K} h σ a => by
        dsimp only [fibUAtDepFibFam, fibUAtDepHSFam]
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hbtp : (b.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.1 =
            (B.app (op K) (fibUAtExtPt (A := A) γ σ a)).down :=
          show ((b ≫ fibUAt.{v, w}.tp).app (op K) (fibUAtExtPt (A := A) γ σ a)).down = _ from
            congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b_tp (op K))
              (fibUAtExtPt (A := A) γ σ a))
        have haux : ∀ (X₁ X₂ : FibFam.{v} K) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 K)),
            HEq (X₂.fam.restr h (𝟙 K) (cast (congrArg (fun Y : FibFam.{v} K => Y.fam.fiber (𝟙 K)) ‹X₁ = X₂›) x))
                (X₁.fam.restr h (𝟙 K) x) := by rintro _ _ rfl _; rfl
        refine (haux _ _ hbtp _).trans ?_
        have hnat := congrArg ULift.down
          (ConcreteCategory.congr_hom (b.naturality h.op) (fibUAtExtPt (A := A) γ σ a))
        have hsnd : ∀ {p q : Σ X : FibFam.{v} L, X.fam.fiber (𝟙 L)}, p = q → HEq p.2 q.2 := by
          rintro _ _ rfl; rfl
        have h2 : HEq ((b.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.1.fam.restr h (𝟙 K)
            (b.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.2)
            (b.app (op L) ((fibUAt.{v, w}.ext A).map h.op (fibUAtExtPt (A := A) γ σ a))).down.2 :=
          (hsnd hnat).symm
        refine h2.trans ?_
        rw [fibUAtExt_map_extPt]; rfl⟩⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    have hty : fibPiFam (A.app J (Γ.map f γ)).down (fibUAtDepFibFam B J.unop (Γ.map f γ)) =
        (fibPiFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ)).pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom ((fibUAtPi B).naturality f) γ)
    refine Sigma.ext hty ?_
    have hsub : ∀ (A₁ A₂ : FibFam.{v} J.unop) (_ : A₁ = A₂)
        (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
        (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 J.unop))
        (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 J.unop)),
        (∀ {K : CubeCat} (σ : K ⟶ J.unop) (a₁ : A₁.fam.fiber σ) (a₂ : A₂.fam.fiber σ),
          HEq a₁ a₂ → HEq (fn₁.1 σ a₁) (fn₂.1 σ a₂)) →
        HEq fn₁ fn₂ := by
      rintro _ _ rfl _ _ hB fn₁ fn₂ hfn
      cases eq_of_heq hB
      exact heq_of_eq (Subtype.ext (funext fun K => funext fun σ => funext fun a => eq_of_heq (hfn σ a a HEq.rfl)))
    refine hsub _ _ (congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ)) _ _
      (fibUAtDepFibFam_pull B f.unop γ) _ _ ?_
    intro K σ a₁ a₂ ha
    dsimp only [fibPiFam, pshPiFam]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hpt : fibUAtExtPt (A := A) (Γ.map f γ) σ a₁ =
        fibUAtExtPt (A := A) γ (σ ≫ f.unop) (cast (congrArg (A.app I γ).down.fam.fiber (Category.comp_id _).symm) a₂) := by
      dsimp only [fibUAtExtPt]
      have hγ : Γ.map σ.op (Γ.map f γ) = Γ.map (σ ≫ f.unop).op γ :=
        (ConcreteCategory.congr_hom (Γ.map_comp f σ.op) γ).symm
      exact Sigma.ext hγ ((cast_heq _ _).trans (ha.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    have hsnd : ∀ {p q : Σ X : FibFam.{v} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    exact hsnd (congrArg (fun p => (b.app (op K) p).down) hpt)

def fibUAtUnLam {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (B : fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Ty)
    (f : Γ ⟶ fibUAt.{v, w}.Tm) (f_tp : f ≫ fibUAt.{v, w}.tp = fibUAtPi B) :
    fibUAt.{v, w}.ext A ⟶ fibUAt.{v, w}.Tm where
  app I := TypeCat.ofHom fun ⟨γ, a⟩ =>
    ULift.up ⟨(B.app I ⟨γ, a⟩).down,
      cast (congrArg (fun p => (B.app I p).down.fam.fiber (𝟙 I.unop)) (fibUAtExtPt_id (A := A) γ a))
        ((cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app f_tp I) γ)))
          (f.app I γ).down.2).1 (𝟙 I.unop) a)⟩
  naturality I J σ := by
    apply ConcreteCategory.hom_ext; rintro ⟨γ, a⟩
    apply congrArg ULift.up
    have hB : (B.app J ((fibUAt.{v, w}.ext A).map σ ⟨γ, a⟩)).down = (B.app I ⟨γ, a⟩).down.pull σ.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ) ⟨γ, a⟩)
    refine Sigma.ext hB ?_
    refine (cast_heq _ _).trans ?_
    have hfn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality σ) γ)
    have hftpI : (f.app I γ).down.1 = fibPiFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ) :=
      show ((f ≫ fibUAt.{v, w}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app f_tp I) γ)
    have hftpJ : (f.app J (Γ.map σ γ)).down.1 =
        fibPiFam (A.app J (Γ.map σ γ)).down (fibUAtDepFibFam B J.unop (Γ.map σ γ)) :=
      show ((f ≫ fibUAt.{v, w}.tp).app J (Γ.map σ γ)).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app f_tp J) (Γ.map σ γ))
    have hsnd : ∀ {p q : Σ X : FibFam.{v} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have hf2 : HEq (cast (congrArg (fun X : FibFam.{v} J.unop => X.fam.fiber (𝟙 J.unop)) hftpJ)
          (f.app J (Γ.map σ γ)).down.2)
        ((fibPiFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ)).fam.restr σ.unop (𝟙 I.unop)
          (cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop)) hftpI) (f.app I γ).down.2)) := by
      refine (cast_heq _ _).trans ((hsnd hfn_nat).trans ?_)
      have haux : ∀ (X₁ X₂ : FibFam.{v} I.unop) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₁.fam.restr σ.unop (𝟙 I.unop) x)
            (X₂.fam.restr σ.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) x)) := by
        rintro _ _ rfl _; rfl
      exact haux _ _ hftpI (f.app I γ).down.2
    have hval : ∀ (A₁ A₂ : FibFam.{v} J.unop) (_ : A₁ = A₂)
        (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
        (g₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 J.unop)) (g₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 J.unop)),
        HEq g₁ g₂ →
        ∀ (x₁ : A₁.fam.fiber (𝟙 J.unop)) (x₂ : A₂.fam.fiber (𝟙 J.unop)), HEq x₁ x₂ →
        HEq (g₁.1 (𝟙 J.unop) x₁) (g₂.1 (𝟙 J.unop) x₂) := by
      rintro _ _ rfl _ _ hB' _ _ hg _ _ hx
      cases eq_of_heq hB'; cases eq_of_heq hg; cases eq_of_heq hx; rfl
    refine (hval _ _ (congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ) γ)) _ _
      (fibUAtDepFibFam_pull B σ.unop γ) _ _ hf2 _ _ (cast_heq _ _)).trans ?_
    dsimp only [fibPiFam, pshPiFam]
    refine (cast_heq _ _).trans ?_
    let fnI := cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop)) hftpI) (f.app I γ).down.2
    have hnatI := fnI.2 σ.unop (𝟙 I.unop) a
    have h2 : HEq (fnI.1 (𝟙 J.unop ≫ σ.unop) (cast (congrArg (A.app I γ).down.fam.fiber (Category.comp_id _).symm)
        ((A.app I γ).down.fam.restr σ.unop (𝟙 I.unop) a)))
        (fnI.1 (σ.unop ≫ 𝟙 I.unop) ((A.app I γ).down.fam.restr σ.unop (𝟙 I.unop) a)) := by
      have h3 : ∀ (τ₁ τ₂ : J.unop ⟶ I.unop) (_ : τ₁ = τ₂)
          (x₁ : (A.app I γ).down.fam.fiber (τ₁ ≫ 𝟙 I.unop)) (x₂ : (A.app I γ).down.fam.fiber (τ₂ ≫ 𝟙 I.unop)),
          HEq x₁ x₂ → HEq (fnI.1 τ₁ x₁) (fnI.1 τ₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact h3 _ _ rfl _ _ (cast_heq _ _)
    refine h2.trans (hnatI.symm.trans ?_)
    dsimp only [fibUAtDepFibFam, fibUAtDepHSFam]
    refine (cast_heq _ _).trans ?_
    have haux2 : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj I) (_ : p₁ = p₂)
        (x₁ : (B.app I p₁).down.fam.fiber (𝟙 I.unop)) (x₂ : (B.app I p₂).down.fam.fiber (𝟙 I.unop)),
        HEq x₁ x₂ → HEq ((B.app I p₁).down.fam.restr σ.unop (𝟙 I.unop) x₁)
          ((B.app I p₂).down.fam.restr σ.unop (𝟙 I.unop) x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux2 _ _ (fibUAtExtPt_id (A := A) γ a) _ _ (cast_heq _ _).symm

/-- `PolymorphicPi` structure on `fibUAt.{v, w}`! -/
def fibUAt_polyPi : PolymorphicPi fibUAt.{v, w} fibUAt.{v, w} fibUAt.{v, w} where
  Pi B := fibUAtPi B
  Pi_comp σ A _ eq B := fibUAtPi_comp σ A eq B
  lam B b b_tp := fibUAtLam B b b_tp
  lam_comp {Γ Δ} σ {A σA} eq B b b_tp := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ
    apply congrArg ULift.up
    have hA : (σA.app I δ).down = (A.app I (σ.app I δ)).down := by rw [← eq]; rfl
    have hty : fibPiFam (σA.app I δ).down (fibUAtDepFibFam (fibUAt.{v, w}.substWk σ A σA eq ≫ B) I.unop δ) =
        fibPiFam (A.app I (σ.app I δ)).down (fibUAtDepFibFam B I.unop (σ.app I δ)) :=
      fibPiFam_congr hA (fibUAtDepFibFam_substWk σ eq B I.unop δ)
    refine Sigma.ext hty ?_
    have hsub : ∀ (A₁ A₂ : FibFam.{v} I.unop) (_ : A₁ = A₂)
        (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
        (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 I.unop))
        (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 I.unop)),
        (∀ {K : CubeCat} (τ : K ⟶ I.unop) (a₁ : A₁.fam.fiber τ) (a₂ : A₂.fam.fiber τ),
          HEq a₁ a₂ → HEq (fn₁.1 τ a₁) (fn₂.1 τ a₂)) →
        HEq fn₁ fn₂ := by
      rintro _ _ rfl _ _ hB' fn₁ fn₂ hfn
      cases eq_of_heq hB'
      exact heq_of_eq (Subtype.ext (funext fun K => funext fun τ => funext fun a => eq_of_heq (hfn τ a a HEq.rfl)))
    refine hsub _ _ hA _ _ (fibUAtDepFibFam_substWk σ eq B I.unop δ) _ _ fun {K} τ a₁ a₂ ha => ?_
    dsimp only [fibUAtLam]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hpt : (fibUAt.{v, w}.substWk σ A σA eq).app (op K) (fibUAtExtPt (A := σA) δ τ a₁) =
        fibUAtExtPt (A := A) (σ.app I δ) τ a₂ := by
      have hdisp := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_disp σ A σA eq) (op K)) (fibUAtExtPt (A := σA) δ τ a₁)
      have hvar := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibUAt.{v, w}.substWk_var σ A σA eq) (op K)) (fibUAtExtPt (A := σA) δ τ a₁)
      have hnatσ : σ.app (op K) (Δ.map τ.op δ) = Γ.map τ.op (σ.app I δ) :=
        ConcreteCategory.congr_hom (σ.naturality τ.op) δ
      refine Sigma.ext (hdisp.trans hnatσ) ?_
      have hsnd : ∀ {p q : Σ X : FibFam.{v} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
        rintro _ _ rfl; rfl
      exact (hsnd (congrArg ULift.down hvar)).trans ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))
    have hsnd : ∀ {p q : Σ X : FibFam.{v} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    exact hsnd (congrArg (fun p => (b.app (op K) p).down) hpt)
  lam_tp _ _ _ := by ext; rfl
  unLam B f f_tp := fibUAtUnLam B f f_tp
  unLam_tp _ _ _ := by ext; rfl
  unLam_lam {Γ A} B b b_tp := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; rintro ⟨γ, a⟩
    apply congrArg ULift.up
    have hbtp : (B.app I ⟨γ, a⟩).down = (b.app I ⟨γ, a⟩).down.1 :=
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b_tp I) ⟨γ, a⟩)).symm
    refine Sigma.ext hbtp ?_
    dsimp only [fibUAtUnLam, fibUAtLam]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    rw [fibUAtExtPt_id]
    rfl
  lam_unLam {Γ A} B f f_tp := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    have hftp : fibPiFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ) = (f.app I γ).down.1 :=
      show ((fibUAtPi B).app I γ).down = ((f ≫ fibUAt.{v, w}.tp).app I γ).down from
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app f_tp I) γ)).symm
    refine Sigma.ext hftp ?_
    refine (?_ : HEq _ _).trans
      (cast_heq (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop)) hftp.symm) (f.app I γ).down.2)
    refine heq_of_eq (Subtype.ext (funext fun K => funext fun σ => funext fun a => ?_))
    dsimp only [fibUAtLam, fibUAtUnLam]
    refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
    have hfn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality σ.op) γ)
    have hsnd : ∀ {p q : Σ X : FibFam.{v} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have hftpK : (f.app (op K) (Γ.map σ.op γ)).down.1 =
        fibPiFam (A.app (op K) (Γ.map σ.op γ)).down (fibUAtDepFibFam B K (Γ.map σ.op γ)) :=
      show ((f ≫ fibUAt.{v, w}.tp).app (op K) (Γ.map σ.op γ)).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app f_tp (op K)) (Γ.map σ.op γ))
    have hf2 : HEq (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K)) hftpK)
          (f.app (op K) (Γ.map σ.op γ)).down.2)
        ((fibPiFam (A.app I γ).down (fibUAtDepFibFam B I.unop γ)).fam.restr σ (𝟙 I.unop)
          (cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop)) hftp.symm) (f.app I γ).down.2)) := by
      refine (cast_heq _ _).trans ((hsnd hfn_nat).trans ?_)
      have haux : ∀ (X₁ X₂ : FibFam.{v} I.unop) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₁.fam.restr σ (𝟙 I.unop) x)
            (X₂.fam.restr σ (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) x)) := by
        rintro _ _ rfl _; rfl
      exact haux _ _ hftp.symm (f.app I γ).down.2
    have hval : ∀ (A₁ A₂ : FibFam.{v} K) (_ : A₁ = A₂)
        (B₁ : DepFibFam.{v} A₁) (B₂ : DepFibFam.{v} A₂) (_ : HEq B₁ B₂)
        (g₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 K)) (g₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 K)),
        HEq g₁ g₂ →
        ∀ (x₁ : A₁.fam.fiber (𝟙 K)) (x₂ : A₂.fam.fiber (𝟙 K)), HEq x₁ x₂ →
        HEq (g₁.1 (𝟙 K) x₁) (g₂.1 (𝟙 K) x₂) := by
      rintro _ _ rfl _ _ hB' _ _ hg _ _ hx
      cases eq_of_heq hB'; cases eq_of_heq hg; cases eq_of_heq hx; rfl
    have hAnat : (A.app (op K) (Γ.map σ.op γ)).down = (A.app I γ).down.pull σ :=
      congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
    refine (hval _ _ hAnat _ _ (fibUAtDepFibFam_pull B σ γ) _ _ hf2 _ _ (cast_heq _ _)).trans ?_
    dsimp only [fibPiFam, pshPiFam]
    exact cast_heq _ _

end FibUAtPiSig

/-- `SigSeq` instance on `cubicalUHomSeq`! -/
instance cubicalSigSeq : cubicalUHomSeq.SigSeq :=
  sigSeqOfMonomorphic cubicalUHomSeq fun i h => match i with
    | 0 => fibUAt_polySigma.{0, 4}
    | 1 => fibUAt_polySigma.{1, 4}
    | 2 => fibUAt_polySigma.{2, 4}
    | 3 => fibUAt_polySigma.{3, 4}
    | _ + 4 => False.elim (by dsimp [cubicalUHomSeq] at h; omega)

/-- `PiSeq` instance on `cubicalUHomSeq`! -/
instance cubicalPiSeq : cubicalUHomSeq.PiSeq :=
  UHomSeq.PiSeq.ofMonomorphic cubicalUHomSeq fun i h => match i with
    | 0 => fibUAt_polyPi.{0, 4}
    | 1 => fibUAt_polyPi.{1, 4}
    | 2 => fibUAt_polyPi.{2, 4}
    | 3 => fibUAt_polyPi.{3, 4}
    | _ + 4 => False.elim (by dsimp [cubicalUHomSeq] at h; omega)

/-! ## 3. Discrete Types (`Empty`, `Unit`, `Bool`, `Nat`) & Large Eliminators -/

section DiscreteTypes

/-- Constant discrete type `D : Type 0` in `fibUAt.{0, 4}`. -/
def constDiscTy (D : Type 0) {Γ : cSet.{4}} : Γ ⟶ fibUAt.{0, 4}.Ty where
  app I := TypeCat.ofHom fun _ => ULift.up (FibFam.ofDiscrete D I.unop)

/-- Constant discrete term `d : D` in `fibUAt.{0, 4}`. -/
def constDiscTm (D : Type 0) (d : D) {Γ : cSet.{4}} : Γ ⟶ fibUAt.{0, 4}.Tm where
  app I := TypeCat.ofHom fun _ => ULift.up ⟨FibFam.ofDiscrete D I.unop, d⟩

/-- Extract the underlying value `D` of a term `x : Γ ⟶ fibUAt.{0, 4}.Tm` of type `constDiscTy D`. -/
def discTmVal {D : Type 0} {Γ : cSet.{4}} (x : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hx : x ≫ fibUAt.{0, 4}.tp = constDiscTy D) (I : CubeCatᵒᵖ) (γ : Γ.obj I) : D :=
  cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hx I) γ)))
    (x.app I γ).down.2

theorem discTmVal_natural {D : Type 0} {Γ : cSet.{4}} (x : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hx : x ≫ fibUAt.{0, 4}.tp = constDiscTy D) {I J : CubeCatᵒᵖ} (f : I ⟶ J) (γ : Γ.obj I) :
    discTmVal x hx J (Γ.map f γ) = discTmVal x hx I γ := by
  dsimp only [discTmVal]
  have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (x.naturality f) γ)
  have hsnd : ∀ {p q : Σ X : FibFam.{0} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  have htpI : (x.app I γ).down.1 = FibFam.ofDiscrete D I.unop :=
    show ((x ≫ fibUAt.{0, 4}.tp).app I γ).down = ((constDiscTy D).app I γ).down from
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hx I) γ)
  refine eq_of_heq ((cast_heq _ _).trans ((hsnd hnat).trans ?_))
  have haux : ∀ (X : FibFam.{0} I.unop) (hX : X = FibFam.ofDiscrete D I.unop) (a : X.fam.fiber (𝟙 I.unop)),
      HEq (X.fam.restr f.unop (𝟙 I.unop) a)
        (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) hX) a) := by
    rintro _ rfl _; rfl
  exact haux _ htpI (x.app I γ).down.2

theorem discTmVal_comp {D : Type 0} {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ)
    (x : Γ ⟶ fibUAt.{0, 4}.Tm) (hx : x ≫ fibUAt.{0, 4}.tp = constDiscTy D)
    (I : CubeCatᵒᵖ) (δ : Δ.obj I) :
    discTmVal (σ ≫ x) (by rw [Category.assoc, hx]; rfl) I δ = discTmVal x hx I (σ.app I δ) := rfl

theorem discTmVal_const {D : Type 0} (d : D) {Γ : cSet.{4}} (I : CubeCatᵒᵖ) (γ : Γ.obj I) :
    discTmVal (constDiscTm D d (Γ := Γ)) rfl I γ = d := rfl

theorem sec_constDisc_app {D : Type 0} {Γ : cSet.{4}} (x : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hx : x ≫ fibUAt.{0, 4}.tp = constDiscTy D) (I : CubeCatᵒᵖ) (γ : Γ.obj I) :
    (fibUAt.{0, 4}.sec (constDiscTy D) x hx).app I γ = ⟨γ, discTmVal x hx I γ⟩ := by
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{0, 4}.sec_disp (constDiscTy D) x hx) I) γ
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{0, 4}.sec_var (constDiscTy D) x hx) I) γ
  refine Sigma.ext h1 ?_
  have hsnd : ∀ {p q : Σ X : FibFam.{0} I.unop, X.fam.fiber (𝟙 I.unop)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  exact (hsnd (congrArg ULift.down h2)).trans (cast_heq _ _).symm

/-! ### 3a. Generic large eliminators targeting any `U : UnstructuredUniverse cSet.{4}` -/

section LargeElims

variable (U : UnstructuredUniverse cSet.{4})

/-- Yoneda morphism `y(I) ⟶ Γ` corresponding to `γ : Γ.obj (op I)`. -/
def yonedaPt {Γ : cSet.{4}} {I : CubeCat} (γ : Γ.obj (op I)) :
    (yoneda.obj I ⋙ uliftFunctor.{4, 0} : cSet.{4}) ⟶ Γ where
  app J := TypeCat.ofHom fun (f : ULift.{4} (J.unop ⟶ I)) => Γ.map f.down.op γ
  naturality J K g := by
    apply ConcreteCategory.hom_ext; intro f
    exact ConcreteCategory.congr_hom (Γ.map_comp f.down.op g) γ

def fibUAtEmptyRec {Γ : cSet.{4}}
    (_M : fibUAt.{0, 4}.ext (constDiscTy PEmpty.{1} (Γ := Γ)) ⟶ U.Ty)
    (e : Γ ⟶ fibUAt.{0, 4}.Tm) (he : e ≫ fibUAt.{0, 4}.tp = constDiscTy PEmpty.{1}) :
    Γ ⟶ U.Tm where
  app I := TypeCat.ofHom fun γ => (discTmVal e he I γ).elim
  naturality I _ _ := by
    apply ConcreteCategory.hom_ext; intro γ
    exact (discTmVal e he I γ).elim

theorem fibUAtEmptyRec_tp {Γ : cSet.{4}}
    (M : fibUAt.{0, 4}.ext (constDiscTy PEmpty.{1} (Γ := Γ)) ⟶ U.Ty)
    (e : Γ ⟶ fibUAt.{0, 4}.Tm) (he : e ≫ fibUAt.{0, 4}.tp = constDiscTy PEmpty.{1}) :
    fibUAtEmptyRec U M e he ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy PEmpty.{1}) e he ≫ M := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  exact (discTmVal e he I γ).elim

theorem comp_fibUAtEmptyRec {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ)
    (M : fibUAt.{0, 4}.ext (constDiscTy PEmpty.{1} (Γ := Γ)) ⟶ U.Ty)
    (e : Γ ⟶ fibUAt.{0, 4}.Tm) (he : e ≫ fibUAt.{0, 4}.tp = constDiscTy PEmpty.{1}) :
    σ ≫ fibUAtEmptyRec U M e he =
      fibUAtEmptyRec U (fibUAt.{0, 4}.substWk σ (constDiscTy PEmpty.{1}) (constDiscTy PEmpty.{1}) rfl ≫ M)
        (σ ≫ e) (by rw [Category.assoc, he]; rfl) := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ
  exact (discTmVal e he I (σ.app I δ)).elim

theorem fibUAtUnitRec_tp {Γ : cSet.{4}}
    (M : fibUAt.{0, 4}.ext (constDiscTy PUnit.{1} (Γ := Γ)) ⟶ U.Ty)
    (r : Γ ⟶ U.Tm)
    (hr : r ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy PUnit.{1}) (constDiscTm PUnit.{1} PUnit.unit) rfl ≫ M)
    (u : Γ ⟶ fibUAt.{0, 4}.Tm) (hu : u ≫ fibUAt.{0, 4}.tp = constDiscTy PUnit.{1}) :
    r ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy PUnit.{1}) u hu ≫ M := by
  rw [hr]
  congr 1
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  rw [sec_constDisc_app, sec_constDisc_app]
  rfl

def fibUAtBoolRec {Γ : cSet.{4}}
    (_M : fibUAt.{0, 4}.ext (constDiscTy Bool (Γ := Γ)) ⟶ U.Ty)
    (t : Γ ⟶ U.Tm)
    (f : Γ ⟶ U.Tm)
    (b : Γ ⟶ fibUAt.{0, 4}.Tm) (hb : b ≫ fibUAt.{0, 4}.tp = constDiscTy Bool) :
    Γ ⟶ U.Tm where
  app I := TypeCat.ofHom fun γ =>
    match discTmVal b hb I γ with
    | true => t.app I γ
    | false => f.app I γ
  naturality I J σ := by
    apply ConcreteCategory.hom_ext; intro γ
    change (match discTmVal b hb J (Γ.map σ γ) with | true => t.app J (Γ.map σ γ) | false => f.app J (Γ.map σ γ)) =
      U.Tm.map σ (match discTmVal b hb I γ with | true => t.app I γ | false => f.app I γ)
    rw [discTmVal_natural b hb σ γ]
    cases discTmVal b hb I γ
    · exact ConcreteCategory.congr_hom (f.naturality σ) γ
    · exact ConcreteCategory.congr_hom (t.naturality σ) γ

theorem fibUAtBoolRec_tp {Γ : cSet.{4}}
    (M : fibUAt.{0, 4}.ext (constDiscTy Bool (Γ := Γ)) ⟶ U.Ty)
    (t : Γ ⟶ U.Tm)
    (ht : t ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Bool) (constDiscTm Bool true) rfl ≫ M)
    (f : Γ ⟶ U.Tm)
    (hf : f ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Bool) (constDiscTm Bool false) rfl ≫ M)
    (b : Γ ⟶ fibUAt.{0, 4}.Tm) (hb : b ≫ fibUAt.{0, 4}.tp = constDiscTy Bool) :
    fibUAtBoolRec U M t f b hb ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Bool) b hb ≫ M := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  change U.tp.app I (match discTmVal b hb I γ with | true => t.app I γ | false => f.app I γ) =
    M.app I ((fibUAt.{0, 4}.sec (constDiscTy Bool) b hb).app I γ)
  rw [sec_constDisc_app]
  cases h : discTmVal b hb I γ
  · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ
    change U.tp.app I (f.app I γ) =
      M.app I ((fibUAt.{0, 4}.sec (constDiscTy Bool) (constDiscTm Bool false) rfl).app I γ) at h1
    rw [sec_constDisc_app] at h1
    exact h1
  · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app ht I) γ
    change U.tp.app I (t.app I γ) =
      M.app I ((fibUAt.{0, 4}.sec (constDiscTy Bool) (constDiscTm Bool true) rfl).app I γ) at h1
    rw [sec_constDisc_app] at h1
    exact h1

def fibUAtNatSucc {Γ : cSet.{4}} (n : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hn : n ≫ fibUAt.{0, 4}.tp = constDiscTy Nat) : Γ ⟶ fibUAt.{0, 4}.Tm where
  app I := TypeCat.ofHom fun γ => ULift.up ⟨FibFam.ofDiscrete Nat I.unop, (discTmVal n hn I γ) + 1⟩
  naturality I J σ := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    exact Sigma.ext rfl (heq_of_eq (congrArg Nat.succ (discTmVal_natural n hn σ γ)))

/-- Global `Nat` recursor at a fixed numeral `k : Nat`, targeting any `U : UnstructuredUniverse cSet.{4}`. -/
def fibUAtNatRecAt {Γ : cSet.{4}}
    (M : fibUAt.{0, 4}.ext (constDiscTy Nat (Γ := Γ)) ⟶ U.Ty)
    (z : Γ ⟶ U.Tm)
    (hz : z ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat 0) rfl ≫ M)
    (step : U.ext M ⟶ U.Tm)
    (hstep : step ≫ U.tp =
      U.disp M ≫
        fibUAt.{0, 4}.substCons (fibUAt.{0, 4}.disp (constDiscTy Nat)) (constDiscTy Nat)
          (fibUAtNatSucc (fibUAt.{0, 4}.var (constDiscTy Nat)) (by rw [UnstructuredUniverse.var_tp]; rfl)) rfl ≫ M) :
    (k : Nat) → Σ' (x : Γ ⟶ U.Tm), x ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat k) rfl ≫ M
  | 0 => ⟨z, hz⟩
  | k + 1 =>
    let prev := fibUAtNatRecAt M z hz step hstep k
    ⟨U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat k) rfl) M prev.1 prev.2 ≫ step, by
      rw [Category.assoc, hstep, ← Category.assoc, ← Category.assoc, U.substCons_disp]
      congr 1
      apply (fibUAt.{0, 4}.disp_pullback (constDiscTy Nat)).hom_ext
      · rw [Category.assoc, fibUAt.{0, 4}.substCons_var, fibUAt.{0, 4}.sec_var]
        apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
        change ULift.up (⟨FibFam.ofDiscrete Nat I.unop, _ + 1⟩ : Σ X : FibFam.{0} I.unop, X.fam.fiber (𝟙 I.unop)) =
          ULift.up (⟨FibFam.ofDiscrete Nat I.unop, k + 1⟩ : Σ X : FibFam.{0} I.unop, X.fam.fiber (𝟙 I.unop))
        apply congrArg ULift.up; refine Sigma.ext rfl ?_
        have hsec := sec_constDisc_app (constDiscTm Nat k (Γ := Γ)) rfl I γ
        have hval : discTmVal (fibUAt.{0, 4}.var (constDiscTy Nat)) (by rw [UnstructuredUniverse.var_tp]; rfl) I
            ((fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat k) rfl).app I γ) = k := by
          rw [hsec]; rfl
        exact heq_of_eq (congrArg Nat.succ hval)
      · rw [Category.assoc, fibUAt.{0, 4}.substCons_disp, fibUAt.{0, 4}.sec_disp, fibUAt.{0, 4}.sec_disp]⟩

theorem comp_fibUAtNatRecAt {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ)
    (M : fibUAt.{0, 4}.ext (constDiscTy Nat (Γ := Γ)) ⟶ U.Ty)
    (z : Γ ⟶ U.Tm)
    (hz : z ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat 0) rfl ≫ M)
    (step : U.ext M ⟶ U.Tm)
    (hstep : step ≫ U.tp =
      U.disp M ≫
        fibUAt.{0, 4}.substCons (fibUAt.{0, 4}.disp (constDiscTy Nat)) (constDiscTy Nat)
          (fibUAtNatSucc (fibUAt.{0, 4}.var (constDiscTy Nat)) (by rw [UnstructuredUniverse.var_tp]; rfl)) rfl ≫ M)
    (hz' hstep') (k : Nat) :
    σ ≫ (fibUAtNatRecAt U M z hz step hstep k).1 =
      (fibUAtNatRecAt U
        (fibUAt.{0, 4}.substWk σ (constDiscTy Nat) (constDiscTy Nat) rfl ≫ M)
        (σ ≫ z) hz'
        (U.substWk (fibUAt.{0, 4}.substWk σ (constDiscTy Nat) (constDiscTy Nat) rfl) M _ rfl ≫ step)
        hstep' k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [fibUAtNatRecAt]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply (U.disp_pullback M).hom_ext
    · rw [Category.assoc, U.substCons_var, Category.assoc, U.substWk_var, U.substCons_var, ih]
    · rw [Category.assoc, U.substCons_disp, Category.assoc, U.substWk_disp, ← Category.assoc, U.substCons_disp]
      apply (fibUAt.{0, 4}.disp_pullback (constDiscTy Nat)).hom_ext
      · rw [Category.assoc, fibUAt.{0, 4}.sec_var, Category.assoc, fibUAt.{0, 4}.substWk_var, fibUAt.{0, 4}.sec_var]
        rfl
      · rw [Category.assoc, fibUAt.{0, 4}.sec_disp, Category.comp_id,
          Category.assoc, fibUAt.{0, 4}.substWk_disp, ← Category.assoc, fibUAt.{0, 4}.sec_disp, Category.id_comp]

def fibUAtNatRec {Γ : cSet.{4}}
    (M : fibUAt.{0, 4}.ext (constDiscTy Nat (Γ := Γ)) ⟶ U.Ty)
    (z : Γ ⟶ U.Tm)
    (hz : z ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat 0) rfl ≫ M)
    (step : U.ext M ⟶ U.Tm)
    (hstep : step ≫ U.tp =
      U.disp M ≫
        fibUAt.{0, 4}.substCons (fibUAt.{0, 4}.disp (constDiscTy Nat)) (constDiscTy Nat)
          (fibUAtNatSucc (fibUAt.{0, 4}.var (constDiscTy Nat)) (by rw [UnstructuredUniverse.var_tp]; rfl)) rfl ≫ M)
    (n : Γ ⟶ fibUAt.{0, 4}.Tm) (hn : n ≫ fibUAt.{0, 4}.tp = constDiscTy Nat) :
    Γ ⟶ U.Tm where
  app I := TypeCat.ofHom fun γ => (fibUAtNatRecAt U M z hz step hstep (discTmVal n hn I γ)).1.app I γ
  naturality I J σ := by
    apply ConcreteCategory.hom_ext; intro γ
    change (fibUAtNatRecAt U M z hz step hstep (discTmVal n hn J (Γ.map σ γ))).1.app J (Γ.map σ γ) = _
    rw [discTmVal_natural n hn σ γ]
    exact ConcreteCategory.congr_hom ((fibUAtNatRecAt U M z hz step hstep _).1.naturality σ) γ

theorem fibUAtNatRec_tp {Γ : cSet.{4}}
    (M : fibUAt.{0, 4}.ext (constDiscTy Nat (Γ := Γ)) ⟶ U.Ty)
    (z : Γ ⟶ U.Tm)
    (hz : z ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat 0) rfl ≫ M)
    (step : U.ext M ⟶ U.Tm)
    (hstep : step ≫ U.tp =
      U.disp M ≫
        fibUAt.{0, 4}.substCons (fibUAt.{0, 4}.disp (constDiscTy Nat)) (constDiscTy Nat)
          (fibUAtNatSucc (fibUAt.{0, 4}.var (constDiscTy Nat)) (by rw [UnstructuredUniverse.var_tp]; rfl)) rfl ≫ M)
    (n : Γ ⟶ fibUAt.{0, 4}.Tm) (hn : n ≫ fibUAt.{0, 4}.tp = constDiscTy Nat) :
    fibUAtNatRec U M z hz step hstep n hn ≫ U.tp =
      fibUAt.{0, 4}.sec (constDiscTy Nat) n hn ≫ M := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAtNatRecAt U M z hz step hstep (discTmVal n hn I γ)).2 I) γ
  change U.tp.app I ((fibUAtNatRecAt U M z hz step hstep (discTmVal n hn I γ)).1.app I γ) =
    M.app I ((fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat (discTmVal n hn I γ)) rfl).app I γ) at h
  change U.tp.app I ((fibUAtNatRecAt U M z hz step hstep (discTmVal n hn I γ)).1.app I γ) =
    M.app I ((fibUAt.{0, 4}.sec (constDiscTy Nat) n hn).app I γ)
  rw [sec_constDisc_app] at h ⊢
  exact h

theorem fibUAtNatRec_succ {Γ : cSet.{4}}
    (M : fibUAt.{0, 4}.ext (constDiscTy Nat (Γ := Γ)) ⟶ U.Ty)
    (z : Γ ⟶ U.Tm)
    (hz : z ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat 0) rfl ≫ M)
    (step : U.ext M ⟶ U.Tm)
    (hstep : step ≫ U.tp =
      U.disp M ≫
        fibUAt.{0, 4}.substCons (fibUAt.{0, 4}.disp (constDiscTy Nat)) (constDiscTy Nat)
          (fibUAtNatSucc (fibUAt.{0, 4}.var (constDiscTy Nat)) (by rw [UnstructuredUniverse.var_tp]; rfl)) rfl ≫ M)
    (n : Γ ⟶ fibUAt.{0, 4}.Tm) (hn : n ≫ fibUAt.{0, 4}.tp = constDiscTy Nat) :
    fibUAtNatRec U M z hz step hstep (fibUAtNatSucc n hn) rfl =
      U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) n hn) M
        (fibUAtNatRec U M z hz step hstep n hn) (fibUAtNatRec_tp U M z hz step hstep n hn) ≫ step := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  let k := discTmVal n hn I γ
  have hy_eq :
      yonedaPt (I := I.unop) γ ≫
        U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat k) rfl) M
          (fibUAtNatRecAt U M z hz step hstep k).1 (fibUAtNatRecAt U M z hz step hstep k).2 =
      yonedaPt (I := I.unop) γ ≫
        U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) n hn) M
          (fibUAtNatRec U M z hz step hstep n hn) (fibUAtNatRec_tp U M z hz step hstep n hn) := by
    apply (U.disp_pullback M).hom_ext
    · rw [Category.assoc, U.substCons_var, Category.assoc, U.substCons_var]
      apply NatTrans.ext; funext J; apply ConcreteCategory.hom_ext; intro f
      change (fibUAtNatRecAt U M z hz step hstep k).1.app J (Γ.map f.down.op γ) =
        (fibUAtNatRecAt U M z hz step hstep (discTmVal n hn J (Γ.map f.down.op γ))).1.app J (Γ.map f.down.op γ)
      rw [discTmVal_natural n hn f.down.op γ]
    · rw [Category.assoc, U.substCons_disp, Category.assoc, U.substCons_disp]
      apply NatTrans.ext; funext J; apply ConcreteCategory.hom_ext; intro f
      change (fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat k) rfl).app J (Γ.map f.down.op γ) =
        (fibUAt.{0, 4}.sec (constDiscTy Nat) n hn).app J (Γ.map f.down.op γ)
      rw [sec_constDisc_app, sec_constDisc_app, discTmVal_natural n hn f.down.op γ]
      rfl
  have hpt :
      ((yonedaPt (I := I.unop) γ ≫
        U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat k) rfl) M
          (fibUAtNatRecAt U M z hz step hstep k).1 (fibUAtNatRecAt U M z hz step hstep k).2).app I) (ULift.up (𝟙 I.unop)) =
      ((yonedaPt (I := I.unop) γ ≫
        U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) n hn) M
          (fibUAtNatRec U M z hz step hstep n hn) (fibUAtNatRec_tp U M z hz step hstep n hn)).app I) (ULift.up (𝟙 I.unop)) :=
    congrArg (fun f => f (ULift.up (𝟙 I.unop))) (NatTrans.congr_app hy_eq I)
  have hγid : Γ.map (𝟙 I) γ = γ := ConcreteCategory.congr_hom (Γ.map_id I) γ
  change (U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat k) rfl) M
        (fibUAtNatRecAt U M z hz step hstep k).1 (fibUAtNatRecAt U M z hz step hstep k).2).app I (Γ.map (𝟙 I) γ) =
      (U.substCons (fibUAt.{0, 4}.sec (constDiscTy Nat) n hn) M
        (fibUAtNatRec U M z hz step hstep n hn) (fibUAtNatRec_tp U M z hz step hstep n hn)).app I (Γ.map (𝟙 I) γ) at hpt
  rw [hγid] at hpt
  exact congrArg (step.app I) hpt

theorem comp_fibUAtNatRec {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ)
    (M : fibUAt.{0, 4}.ext (constDiscTy Nat (Γ := Γ)) ⟶ U.Ty)
    (z : Γ ⟶ U.Tm)
    (hz : z ≫ U.tp = fibUAt.{0, 4}.sec (constDiscTy Nat) (constDiscTm Nat 0) rfl ≫ M)
    (step : U.ext M ⟶ U.Tm)
    (hstep : step ≫ U.tp =
      U.disp M ≫
        fibUAt.{0, 4}.substCons (fibUAt.{0, 4}.disp (constDiscTy Nat)) (constDiscTy Nat)
          (fibUAtNatSucc (fibUAt.{0, 4}.var (constDiscTy Nat)) (by rw [UnstructuredUniverse.var_tp]; rfl)) rfl ≫ M)
    (n : Γ ⟶ fibUAt.{0, 4}.Tm) (hn : n ≫ fibUAt.{0, 4}.tp = constDiscTy Nat)
    (hz' hstep') :
    σ ≫ fibUAtNatRec U M z hz step hstep n hn =
      fibUAtNatRec U
        (fibUAt.{0, 4}.substWk σ (constDiscTy Nat) (constDiscTy Nat) rfl ≫ M)
        (σ ≫ z) hz'
        (U.substWk (fibUAt.{0, 4}.substWk σ (constDiscTy Nat) (constDiscTy Nat) rfl) M _ rfl ≫ step)
        hstep' (σ ≫ n) (by rw [Category.assoc, hn]; rfl) := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ
  change (σ ≫ (fibUAtNatRecAt U M z hz step hstep (discTmVal n hn I (σ.app I δ))).1).app I δ =
    (fibUAtNatRecAt U _ (σ ≫ z) hz' _ hstep' (discTmVal (σ ≫ n) _ I δ)).1.app I δ
  rw [discTmVal_comp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (comp_fibUAtNatRecAt U σ M z hz step hstep hz' hstep' (discTmVal n hn I (σ.app I δ))) I) δ

end LargeElims

end DiscreteTypes

/-! ## 4. `FiniteSeq` and `NatSeq` Instances on `cubicalUHomSeq` -/

/-- `FiniteSeq` instance on `cubicalUHomSeq` (`Empty`, `Unit`, `Bool` at level 0,
    large elimination into all levels `j ∈ {0, 1, 2, 3}`). -/
instance cubicalFiniteSeq : cubicalUHomSeq.FiniteSeq where
  empty := constDiscTy PEmpty.{1}
  comp_empty _ := rfl
  emptyRec j _ {Γ} M e he := fibUAtEmptyRec cubicalUHomSeq[j] M e he
  emptyRec_tp {j _ _} M e he := fibUAtEmptyRec_tp cubicalUHomSeq[j] M e he
  comp_emptyRec {j _ _ _} σ M e he := comp_fibUAtEmptyRec cubicalUHomSeq[j] σ M e he

  unit := constDiscTy PUnit.{1}
  comp_unit _ := rfl
  star := constDiscTm PUnit.{1} PUnit.unit
  star_tp := rfl
  comp_star _ := rfl
  unitRec _ _ {Γ} _ r _ _ _ := r
  unitRec_tp {j _ _} M r hr u hu := fibUAtUnitRec_tp cubicalUHomSeq[j] M r hr u hu
  unitRec_star _ _ _ := rfl
  comp_unitRec _ _ _ _ _ _ := rfl

  bool := constDiscTy Bool
  comp_bool _ := rfl
  btrue := constDiscTm Bool true
  btrue_tp := rfl
  comp_btrue _ := rfl
  bfalse := constDiscTm Bool false
  bfalse_tp := rfl
  comp_bfalse _ := rfl
  boolRec j _ {Γ} M t _ f _ b hb := fibUAtBoolRec cubicalUHomSeq[j] M t f b hb
  boolRec_tp {j _ _} M t ht f hf b hb := fibUAtBoolRec_tp cubicalUHomSeq[j] M t ht f hf b hb
  boolRec_btrue _ _ _ _ _ := rfl
  boolRec_bfalse _ _ _ _ _ := rfl
  comp_boolRec _ _ _ _ _ _ _ _ := rfl

/-- `NatSeq` instance on `cubicalUHomSeq` (`Nat` at level 0,
    large elimination into all levels `j ∈ {0, 1, 2, 3}`). -/
instance cubicalNatSeq : cubicalUHomSeq.NatSeq where
  nat := constDiscTy Nat
  comp_nat _ := rfl
  zero := constDiscTm Nat 0
  zero_tp := rfl
  comp_zero _ := rfl
  succ n hn := fibUAtNatSucc n hn
  succ_tp _ _ := rfl
  comp_succ _ _ _ := rfl
  natRec j _ {Γ} M z hz step hstep n hn := fibUAtNatRec cubicalUHomSeq[j] M z hz step hstep n hn
  natRec_tp {j _ _} M z hz step hstep n hn := fibUAtNatRec_tp cubicalUHomSeq[j] M z hz step hstep n hn
  natRec_zero _ _ _ _ _ := rfl
  natRec_succ {j _ _} M z hz step hstep n hn := fibUAtNatRec_succ cubicalUHomSeq[j] M z hz step hstep n hn
  comp_natRec {j _ _ _} σ M z hz step hstep n hn := comp_fibUAtNatRec cubicalUHomSeq[j] σ M z hz step hstep n hn _ _

end

end Cubical
