import HoTTLean.Frontend.Commands

/-! Test universe-polymorphic definitions and axioms in SynthLean (#143). -/

declare_theory polytt

/-! ## Polymorphic definitions -/

polytt def polyId.{u} {A : Type u} (a : A) : A := a

polytt def polyComp.{u, v, w} {A : Type u} {B : Type v} {C : Type w}
    (g : B → C) (f : A → B) (x : A) : C :=
  g (f x)

polytt noncomputable def polyTransport.{u, v} {A : Type u} (P : A → Type v)
    {a b : A} (p : Identity a b) (x : P a) : P b :=
  p.rec x

polytt noncomputable def polyAp.{u, v} {A : Type u} {B : Type v} (f : A → B)
    {a b : A} (p : Identity a b) : Identity (f a) (f b) :=
  p.rec .rfl

/-! ## Monomorphic instantiations across universe levels -/

polytt def id0 (A : Type 0) (a : A) : A := polyId.{0} a

polytt def id1 (A : Type 1) (a : A) : A := polyId.{1} a

polytt def id0_again (A : Type 0) (a : A) : A := polyId.{0} (polyId.{0} a)

polytt def comp_0_1_0 (A : Type 0) (B : Type 1) (C : Type 0)
    (g : B → C) (f : A → B) (a : A) : C :=
  polyComp.{0, 1, 0} g f a

/-! ## Prelude polymorphic Identity.{u} operations -/

polytt noncomputable def symm_trans_0 {A : Type 0} {a b c : A}
    (p : Identity a b) (q : Identity b c) : Identity c a :=
  Identity.symm (Identity.trans p q)

polytt noncomputable def symm_trans_1 {A : Type 1} {a b c : A}
    (p : Identity a b) (q : Identity b c) : Identity c a :=
  Identity.symm (Identity.trans p q)

polytt noncomputable def transport_0_1 {A : Type 0} (P : A → Type 1)
    {a b : A} (p : Identity a b) (x : P a) : P b :=
  polyTransport.{0, 1} P p x

polytt noncomputable def ap_1_0 {A : Type 1} {B : Type 0} (f : A → B)
    {a b : A} (p : Identity a b) : Identity (f a) (f b) :=
  polyAp.{1, 0} f p

/-! ## Polymorphic axioms -/

polytt axiom Pointed.{u} : Type u

polytt axiom pt.{u} : Pointed.{u}

polytt noncomputable def pt0 : Pointed.{0} := pt.{0}

polytt noncomputable def pt1 : Pointed.{1} := pt.{1}

-- A single monomorphic definition using two universe instances of the same polymorphic axiom.
polytt noncomputable def bothPts : (_ : Pointed.{0}) × Pointed.{1} :=
  ⟨pt.{0}, pt.{1}⟩

/-! ## Verify generated monomorphic CheckedDef / CheckedAx constants -/

#check (polyId_u_0 : SynthLean.CheckedDef _)
#check (polyId_u_1 : SynthLean.CheckedDef _)
#check (polyComp_u_0_1_0 : SynthLean.CheckedDef _)
#check (polyTransport_u_0_1 : SynthLean.CheckedDef _)
#check (polyAp_u_1_0 : SynthLean.CheckedDef _)
#check (Identity.symm_u_0 : SynthLean.CheckedDef _)
#check (Identity.symm_u_1 : SynthLean.CheckedDef _)
#check (Pointed_u_0 : SynthLean.CheckedAx _)
#check (Pointed_u_1 : SynthLean.CheckedAx _)
#check (pt_u_0 : SynthLean.CheckedAx _)
#check (pt_u_1 : SynthLean.CheckedAx _)
