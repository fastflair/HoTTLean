module

public import HoTTLean.Syntax.Inversion
public import HoTTLean.Model.Unstructured.Interpretation

@[expose] public section

/-! ## The internal theory of an unstructured model -/

namespace Model.UnstructuredUniverse.UHomSeq

open SynthLean
open Interpretation
open CategoryTheory ChosenTerminal

universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞] [ChosenTerminal 𝒞]
variable (s : UHomSeq 𝒞)

/-- The signature of the internal theory of `s`.
It includes a name for each semantic term and each semantic type
at every universe level strictly below `univMax`. -/
inductive SigInt
  | tm {l} (llen : l < univMax) (t : 𝟭_ 𝒞 ⟶ s[l].Tm)
  | ty {l} (llen : l < univMax) (A : 𝟭_ 𝒞 ⟶ s[l].Ty)

/-- The internal theory of a model `s`.

The syntactic type of a semantic type constant is the universe it lives in.
The syntactic type of a semantic term constant is (`el` of) its semantic type as a constant. -/
def thyInt : Axioms s.SigInt
  | .tm (l := l) llen t =>
    some ⟨
      (.el (.ax (.ty llen (t ≫ s[l].tp)) (.univ l)), l),
      by simp [Expr.isClosed]; omega⟩
  | .ty (l := l) _ _ =>
    some ⟨
      (.univ l, l + 1),
      by simp [Expr.isClosed]; omega⟩

theorem thyInt_wf : s.thyInt.Wf :=
  fun
    | .tm (l := l) llen t, _, get => by
      simp only [thyInt, Option.some.injEq] at get
      rw [← get]
      apply WfTp.el
      apply WfTm.ax (Al := ⟨(.univ l, l + 1), by simp [Expr.isClosed]; omega⟩) .nil
      · rfl
      · apply WfTp.univ .nil llen
    | .ty (l := l) llen _, _, get => by
      simp only [thyInt, Option.some.injEq] at get
      subst_vars
      apply WfTp.univ .nil llen

/-- Interpretation of the internal signature of `s`. -/
noncomputable def interpSigInt : Interpretation s.SigInt s where
  ax := fun
    | .tm (l := l) _ t, l', _ => if eq : l = l' then some (eq ▸ t) else none
    | .ty (l := l) _ A, l', _ => if eq : l + 1 = l' then some (eq ▸ s.code (by get_elem_tactic) A) else none

variable [s.PiSeq] [s.SigSeq] [s.IdSeq]

theorem interpSigInt_wf : s.interpSigInt.Wf s.thyInt where
  ax := @fun
    | .tm (l := l) llen t, _, get => by
      cases get
      refine ⟨t, by simp [interpSigInt], t ≫ s[l].tp, ?_, rfl⟩
      dsimp only
      refine s.interpSigInt.mem_ofType_el.2 ⟨by get_elem_tactic,
        s.code (by get_elem_tactic) (t ≫ s[l].tp), ?_, s.code_tp .., (s.el_code ..).symm⟩
      simp [ofTerm, interpSigInt, nilCObj]
      exact Part.mem_some _
    | .ty (l := l) llen A, _, get => by
      cases get
      refine ⟨s.code (by get_elem_tactic) A, by simp [interpSigInt],
        (s.homSucc l (by get_elem_tactic)).wkU _, ?_, s.code_tp ..⟩
      dsimp only
      exact s.interpSigInt.mem_ofType_univ.2 ⟨rfl, by simp [nilCObj]⟩

end Model.UnstructuredUniverse.UHomSeq
