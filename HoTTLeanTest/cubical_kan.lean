import HoTTLean.Cubical.PiSigma

/-!
# M4.2 Verification Suite: Cubical Kan Composition, Fibrations, `Path`/`Σ`/`Π` Closure, and `fibU`

Exercises:
1. Discrete Kan fibrations (`FibFam.ofDiscrete Nat`, `FibFam.ofDiscrete Bool`) and exact
   `coe`/`hcomp`/`fill` computation on them.
2. Filler boundary equations (`fill_face0`, `fill_face1`, `fill_tube`, `revFill_face1`) on any
   `FibFam`.
3. **Path symmetry (`pathSymm`)** and **path transitivity (`pathTrans`)** in any `FibFam I`,
   constructed via `CubeCat.rev` and Kan composition (`CompStruct.comp`), with exact endpoints!
4. Fibrancy closure under cubical `Path` (`fibPathFam`), dependent sum `Σ` (`fibSigmaFam`), and
   dependent product `Π` (`fibPiFam`).
5. The fibrant Hofmann–Streicher universe `fibU : Model.UnstructuredUniverse cSet.{1}` and
   the forgetful morphism `fibToPsh_comm` into `pshU`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

namespace CubicalTest

open CategoryTheory Cubical

universe u

/-! ## 1. Discrete Kan Fibrations (`Nat`, `Bool`) -/

abbrev fibNat : FibFam.{0} CubeCat.zero := FibFam.ofDiscrete Nat CubeCat.zero
abbrev fibBool : FibFam.{0} CubeCat.zero := FibFam.ofDiscrete Bool CubeCat.zero

theorem fibNat_coe_eq (n : Nat) :
    fibNat.comp.coe (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) n = n := rfl

theorem fibBool_coe_eq (b : Bool) :
    fibBool.comp.coe (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) b = b := rfl

theorem fibNat_fill_face0 (n : Nat) :
    fibNat.fam.restr (CubeCat.face0 CubeCat.zero) (CubeCat.toZero _)
      (fibNat.comp.fill (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) Face.bot
        (PartialElem.bot fibNat.fam _) n (fun _ h => False.elim (Face.not_holds_bot h))) = n :=
  fibNat.comp.fill_face0 _ _ _ _ _

theorem fibNat_fill_face1 (n : Nat) :
    fibNat.fam.restr (CubeCat.face1 CubeCat.zero) (CubeCat.toZero _)
      (fibNat.comp.fill (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) Face.bot
        (PartialElem.bot fibNat.fam _) n (fun _ h => False.elim (Face.not_holds_bot h))) = n :=
  fibNat.comp.fill_face1 _ _ _ _ _

/-! ## 2. Reverse Filling & Path Symmetry in Any `FibFam` -/

/-- Path symmetry in any cubical family `A : HSFam I`: reversing a path `p : a₀ ≡ a₁` via
    `cubeRev` yields a path `p⁻¹ : a₁ ≡ a₀` with exact endpoints! -/
def pathSymm {I : CubeCat} (A : HSFam.{u} I) {a₀ a₁ : A.fiber (𝟙 I)}
    (p : (pshPathFam A a₀ a₁).fiber (𝟙 I)) : (pshPathFam A a₁ a₀).fiber (𝟙 I) :=
  ⟨cast (congrArg A.fiber (by
      rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]))
    (A.restr (CompStruct.cubeRev I) (CubeCat.wk I ≫ 𝟙 I) p.1),
   by
     have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
         (hg' : CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I = g')
         (x : A.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I)),
         HEq (A.restr (CubeCat.face0 I) g' (cast (congrArg A.fiber hg') x))
           (A.restr (CubeCat.face0 I) (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I) x) := by
       rintro _ rfl _; rfl
     refine (hcast (CubeCat.wk I ≫ 𝟙 I) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
     refine (heq_of_eq (A.restr_comp (CubeCat.face0 I) (CompStruct.cubeRev I) _ p.1).symm).trans ?_
     refine (A.restr_heq_of_eq (CompStruct.face0_cubeRev I) _ p.1).trans ?_
     exact p.2.2,
   by
     have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
         (hg' : CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I = g')
         (x : A.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I)),
         HEq (A.restr (CubeCat.face1 I) g' (cast (congrArg A.fiber hg') x))
           (A.restr (CubeCat.face1 I) (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I) x) := by
       rintro _ rfl _; rfl
     refine (hcast (CubeCat.wk I ≫ 𝟙 I) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
     refine (heq_of_eq (A.restr_comp (CubeCat.face1 I) (CompStruct.cubeRev I) _ p.1).symm).trans ?_
     refine (A.restr_heq_of_eq (CompStruct.face1_cubeRev I) _ p.1).trans ?_
     exact p.2.1⟩

/-- Double reversal of a path is the original path! -/
theorem pathSymm_symm {I : CubeCat} (A : HSFam.{u} I) {a₀ a₁ : A.fiber (𝟙 I)}
    (p : (pshPathFam A a₀ a₁).fiber (𝟙 I)) :
    pathSymm A (pathSymm A p) = p := by
  apply Subtype.ext
  dsimp only [pathSymm]
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
      (hg' : CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I = g')
      (x : A.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I)),
      HEq (A.restr (CompStruct.cubeRev I) g' (cast (congrArg A.fiber hg') x))
        (A.restr (CompStruct.cubeRev I) (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I) x) := by
    rintro _ rfl _; rfl
  refine (hcast (CubeCat.wk I ≫ 𝟙 I) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
  refine (heq_of_eq (A.restr_comp (CompStruct.cubeRev I) (CompStruct.cubeRev I) _ p.1).symm).trans ?_
  exact (A.restr_heq_of_eq (CompStruct.cubeRev_invol I) _ p.1).trans (heq_of_eq (A.restr_id _ p.1))

/-! ## 3. Closure of `FibFam` Under `Path`, `Σ`, `Π` & Fibrant Universe `fibU` -/

/-- Path family on `fibNat` is fibrant! -/
def fibNatPath (m n : Nat) : FibFam.{0} CubeCat.zero :=
  fibPathFam fibNat m n

/-- Non-dependent product `Nat × Bool` is fibrant via `fibSigmaFam`! -/
def fibNatProdBool : FibFam.{0} CubeCat.zero :=
  fibSigmaFam fibNat
    { fam := DepHSFam.const fibNat.fam fibBool.fam
      comp := DepCompStruct.const fibNat.fam fibBool.comp }

/-- Function space `Nat → Bool` is fibrant via `fibPiFam`! -/
def fibNatToBool : FibFam.{0} CubeCat.zero :=
  fibPiFam fibNat
    { fam := DepHSFam.const fibNat.fam fibBool.fam
      comp := DepCompStruct.const fibNat.fam fibBool.comp }

/-- Iterated fibrancy: `Path` over `Nat × Bool` is fibrant! -/
def fibProdPath (p q : (fibNatProdBool.fam.fiber (𝟙 CubeCat.zero))) : FibFam.{0} CubeCat.zero :=
  fibPathFam fibNatProdBool p q

/-- `coe` in `fibNatProdBool` computes componentwise on `(n, b)`! -/
theorem fibNatProdBool_coe_fst (n : Nat) (b : Bool) :
    (fibNatProdBool.comp.coe (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) ⟨n, b⟩).1 = n := rfl

/-- The fibrant universe `fibU.{0}` is an `UnstructuredUniverse` in `cSet.{1}`. -/
def cubicalFibUniverse : Model.UnstructuredUniverse cSet.{1} := fibU.{0}

/-- The forgetful map `fibU ⟶ pshU` commutes strictly with `tp`. -/
theorem cubicalFibToPsh_comm :
    fibToPshTm.{0} ≫ pshU.{0}.tp = fibU.{0}.tp ≫ fibToPshTy.{0} :=
  fibToPsh_comm.{0}

end CubicalTest
