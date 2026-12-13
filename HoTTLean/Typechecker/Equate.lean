import HoTTLean.Typechecker.Evaluate

namespace SynthLean
open Qq

variable {_u : Lean.Level} {χ : Q(Type _u)}

mutual
partial def equateTp (d : Q(Nat)) (vT' vU' : Q(Val $χ)) :
    TypecheckerM Q(∀ {E Γ l T U}, $d = Γ.length →
      ValEqTp E Γ l $vT' T → ValEqTp E Γ l $vU' U → E ∣ Γ ⊢[l] T ≡ U) := do
  let key := (⟨d⟩, ⟨vT'⟩, ⟨vU'⟩)
  if let some pf := (← get).equateTp[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with equateTp := st.equateTp.insert key pf }) do
  let vT : Q(Val $χ) ← whnfVal vT'
  have _ : $vT =Q $vT' := .unsafeIntro
  let vU : Q(Val $χ) ← whnfVal vU'
  have _ : $vU =Q $vU' := .unsafeIntro
  match vT, vU with
  | ~q(.pi $k $k' $vA $vB), ~q(.pi $m $m' $vA' $vB') => do
    let keq ← equateNat q($k) q($m)
    let keq' ← equateNat q($k') q($m')
    let Aeq ← equateTp q($d) q($vA) q($vA')
    let ⟨Bx, Bxpost⟩ ← forceClosTp q($d) q($vA) q($vB)
    let ⟨Bx', Bxpost'⟩ ← forceClosTp q($d) q($vA') q($vB')
    let Beq ← equateTp q($d + 1) q($Bx) q($Bx')
    return q(by as_aux_lemma =>
      introv _ vT vU
      have ⟨_, _, _, vA, vB, eq⟩ := vT.inv_pi
      have ⟨_, _, _, vA', vB', eq'⟩ := vU.inv_pi
      subst_vars
      refine eq.trans_tp ?_ |>.trans_tp eq'.symm_tp
      have Aeq := $Aeq rfl vA vA'
      have Bx := $Bxpost rfl vA vB
      have Bx' := $Bxpost' rfl vA' vB'
      have := $Beq (by simp) Bx (Bx'.conv_ctx (EqCtx.refl Aeq.wf_ctx |>.snoc Aeq.symm_tp))
      gcongr
    )
  | ~q(.sigma $k $k' $vA $vB), ~q(.sigma $m $m' $vA' $vB') => do
    let keq ← equateNat q($k) q($m)
    let keq' ← equateNat q($k') q($m')
    let Aeq ← equateTp q($d) q($vA) q($vA')
    let ⟨Bx, Bxpost⟩ ← forceClosTp q($d) q($vA) q($vB)
    let ⟨Bx', Bxpost'⟩ ← forceClosTp q($d) q($vA') q($vB')
    let Beq ← equateTp q($d + 1) q($Bx) q($Bx')
    return q(by as_aux_lemma =>
      introv _ vT vU
      have ⟨_, _, _, vA, vB, eq⟩ := vT.inv_sigma
      have ⟨_, _, _, vA', vB', eq'⟩ := vU.inv_sigma
      subst_vars
      refine eq.trans_tp ?_ |>.trans_tp eq'.symm_tp
      have Aeq := $Aeq rfl vA vA'
      have Bx := $Bxpost rfl vA vB
      have Bx' := $Bxpost' rfl vA' vB'
      have := $Beq (by simp) Bx (Bx'.conv_ctx (EqCtx.refl Aeq.wf_ctx |>.snoc Aeq.symm_tp))
      gcongr
    )
  | ~q(.Id $vA $va $vb), ~q(.Id $vA' $va' $vb') => do
    let Aeq ← equateTp q($d) q($vA) q($vA')
    let aeq ← equateTm q($d) q($vA) q($va) q($va')
    let beq ← equateTm q($d) q($vA) q($vb) q($vb')
    return q(by as_aux_lemma =>
      introv _ vT vU
      have ⟨_, _, _, vA, va, vb, eq⟩ := vT.inv_Id
      have ⟨_, _, _, vA', va', vb', eq'⟩ := vU.inv_Id
      subst_vars
      apply eq.trans_tp _ |>.trans_tp eq'.symm_tp
      have Aeq := $Aeq rfl vA vA'
      have := $aeq rfl vA va (va'.conv_tp Aeq.symm_tp)
      have := $beq rfl vA vb (vb'.conv_tp Aeq.symm_tp)
      gcongr
    )
  | ~q(.univ _), ~q(.univ _) => do
    return q(by as_aux_lemma =>
      introv _ vT vU
      have ⟨_, eq⟩ := vT.inv_univ
      have ⟨h, eq'⟩ := vU.inv_univ
      subst_vars; cases h
      apply eq.trans_tp _ |>.trans_tp eq'.symm_tp
      have := eq.le_univMax
      apply EqTp.refl_tp <| WfTp.univ eq.wf_ctx (by omega)
    )
  | ~q(.el $na), ~q(.el $na') => do
    let aeq ← equateNeutTm q($d) q($na) q($na')
    return q(by as_aux_lemma =>
      introv deq vT vU
      have ⟨_, na, eq⟩ := vT.inv_el
      have ⟨_, na', eq'⟩ := vU.inv_el
      apply eq.trans_tp _ |>.trans_tp eq'.symm_tp
      have := na.wf_tm.le_univMax
      have ⟨_, _⟩ := $aeq deq na na'
      gcongr
    )
  | ~q(.empty), ~q(.empty) =>
    return q(by as_aux_lemma =>
      introv _ vT vU
      obtain ⟨rfl, eq⟩ := vT.inv_empty
      obtain ⟨_, eq'⟩ := vU.inv_empty
      exact eq.trans_tp eq'.symm_tp
    )
  | ~q(.unit), ~q(.unit) =>
    return q(by as_aux_lemma =>
      introv _ vT vU
      obtain ⟨rfl, eq⟩ := vT.inv_unit
      obtain ⟨_, eq'⟩ := vU.inv_unit
      exact eq.trans_tp eq'.symm_tp
    )
  | ~q(.bool), ~q(.bool) =>
    return q(by as_aux_lemma =>
      introv _ vT vU
      obtain ⟨rfl, eq⟩ := vT.inv_bool
      obtain ⟨_, eq'⟩ := vU.inv_bool
      exact eq.trans_tp eq'.symm_tp
    )
  | ~q(.nat), ~q(.nat) =>
    return q(by as_aux_lemma =>
      introv _ vT vU
      obtain ⟨rfl, eq⟩ := vT.inv_nat
      obtain ⟨_, eq'⟩ := vU.inv_nat
      exact eq.trans_tp eq'.symm_tp
    )
  | vT, vU =>
    throwError "cannot prove normal types are equal\
        {Lean.indentExpr vT |>.nest 2}\
      {Lean.indentD "≡?≡"}\
        {Lean.indentExpr vU |>.nest 2}"

partial def equateTm (d : Q(Nat)) (vT vt vu : Q(Val $χ)) :
    TypecheckerM Q(∀ {E Γ l T t u}, $d = Γ.length →
      ValEqTp E Γ l $vT T → ValEqTm E Γ l $vt t T → ValEqTm E Γ l $vu u T →
      E ∣ Γ ⊢[l] t ≡ u : T) := do
  let key := (⟨d⟩, ⟨vT⟩, ⟨vt⟩, ⟨vu⟩)
  if let some pf := (← get).equateTm[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with equateTm := st.equateTm.insert key pf }) do
  match vT with
  | ~q(.pi _ _ $vA $vB) => do
    let x : Q(Val $χ) := q(.neut (.bvar $d) $vA)
    let ⟨tx, txpost⟩ ← evalApp q($vt) q($x)
    let ⟨ux, uxpost⟩ ← evalApp q($vu) q($x)
    let ⟨Bx, Bxpost⟩ ← forceClosTp q($d) q($vA) q($vB)
    let tueq ← equateTm q($d + 1) q($Bx) q($tx) q($ux)
    return q(by as_aux_lemma =>
      introv _ vT vt vu
      have ⟨_, _, _, vA, vB, eq⟩ := vT.inv_pi
      subst_vars

      -- Apply η law
      apply EqTm.conv_eq _ eq.symm_tp
      replace vt := vt.conv_tp eq
      replace vu := vu.conv_tp eq
      apply EqTm.lam_app vt.wf_tm |>.trans_tm _ |>.trans_tm (EqTm.lam_app vu.wf_tm).symm_tm

      -- Show equality of lambdas
      gcongr
      have := NeutEqTm.bvar (eq.wf_ctx.snoc vA.wf_tp) (Lookup.zero ..)
      simp only [List.length_cons, Nat.sub_zero, Nat.add_one_sub_one] at this
      have xwf := ValEqTm.neut_tm (vA.wk vA.wf_tp) this
      have tx := $txpost (vt.wk vA.wf_tp) xwf
      have ux := $uxpost (vu.wk vA.wf_tp) xwf
      simp only [autosubst] at tx ux
      have Bx := $Bxpost rfl vA vB
      convert ($tueq (by simp) Bx tx ux) using 1 <;> autosubst
    )
  | ~q(.sigma _ _ $vA $vB) => do
    let ⟨tf, tfpost⟩ ← evalFst q($vt)
    let ⟨uf, ufpost⟩ ← evalFst q($vu)
    let feq ← equateTm q($d) q($vA) q($tf) q($uf)
    let ⟨ts, tspost⟩ ← evalSnd q($vt)
    let ⟨us, uspost⟩ ← evalSnd q($vu)
    let ⟨Btf, Btfpost⟩ ← evalClosTp q($vB) q($tf)
    let seq ← equateTm q($d) q($Btf) q($ts) q($us)
    return q(by as_aux_lemma =>
      introv deq vT vt vu
      have ⟨_, _, _, vA, vB, eq⟩ := vT.inv_sigma
      subst_vars

      -- Apply η law
      apply EqTm.conv_eq _ eq.symm_tp
      replace vt := vt.conv_tp eq
      replace vu := vu.conv_tp eq
      apply EqTm.pair_fst_snd vt.wf_tm |>.trans_tm _ |>.trans_tm
        (EqTm.pair_fst_snd vu.wf_tm).symm_tm

      -- Show equality of pairs
      have tf := $tfpost vt
      have uf := $ufpost vu
      have feq := $feq rfl vA tf uf
      apply EqTm.cong_pair (EqTp.refl_tp vB.wf_tp) feq
      . apply $seq rfl
        . apply $Btfpost vB tf
        . apply $tspost vt
        . apply ($uspost vu).conv_tp
          exact vB.wf_tp.subst_eq (EqSb.toSb feq.symm_tm)
    )
  | ~q(.univ _) => do
    let ⟨vA, vApost⟩ ← evalEl q($vt)
    let ⟨vA', vApost'⟩ ← evalEl q($vu)
    let Aeq ← equateTp q($d) q($vA) q($vA')
    return q(by as_aux_lemma =>
      introv deq vT vt vu
      have ⟨_, eq⟩ := vT.inv_univ
      subst_vars

      -- Apply η law
      apply EqTm.conv_eq _ eq.symm_tp
      replace vt := vt.conv_tp eq
      replace vu := vu.conv_tp eq
      apply EqTm.code_el vt.wf_tm |>.trans_tm _ |>.trans_tm
        (EqTm.code_el vu.wf_tm).symm_tm

      apply EqTm.cong_code eq.le_univMax
      exact $Aeq rfl ($vApost vt) ($vApost' vu)
    )
  | _ =>
    match vT, vt, vu with
    | ~q(.Id $vA $va $vb), ~q(.refl _), ~q(.refl _) =>
      return q(by as_aux_lemma =>
        introv deq vT vt vu
        have ⟨_, _, _, eqt, eq⟩ := vt.inv_refl
        have ⟨_, _, _, eqt', eq'⟩ := vu.inv_refl
        subst_vars
        have ⟨_, _, _⟩ := eq.symm_tp.trans_tp eq' |>.inv_Id
        apply eqt.trans_tm _ |>.trans_tm eqt'.symm_tm
        apply EqTm.conv_eq _ eq.symm_tp
        gcongr
      )
    | ~q(.unit), ~q(.star), ~q(.star) =>
      return q(by as_aux_lemma =>
        introv _ _ vt vu
        obtain ⟨rfl, eqt, _⟩ := vt.inv_star
        obtain ⟨_, eqt', _⟩ := vu.inv_star
        exact eqt.trans_tm eqt'.symm_tm
      )
    | ~q(.bool), ~q(.btrue), ~q(.btrue) =>
      return q(by as_aux_lemma =>
        introv _ _ vt vu
        obtain ⟨rfl, eqt, _⟩ := vt.inv_btrue
        obtain ⟨_, eqt', _⟩ := vu.inv_btrue
        exact eqt.trans_tm eqt'.symm_tm
      )
    | ~q(.bool), ~q(.bfalse), ~q(.bfalse) =>
      return q(by as_aux_lemma =>
        introv _ _ vt vu
        obtain ⟨rfl, eqt, _⟩ := vt.inv_bfalse
        obtain ⟨_, eqt', _⟩ := vu.inv_bfalse
        exact eqt.trans_tm eqt'.symm_tm
      )
    | ~q(.nat), ~q(.zero), ~q(.zero) =>
      return q(by as_aux_lemma =>
        introv _ _ vt vu
        obtain ⟨rfl, eqt, _⟩ := vt.inv_zero
        obtain ⟨_, eqt', _⟩ := vu.inv_zero
        exact eqt.trans_tm eqt'.symm_tm
      )
    | ~q(.nat), ~q(.succ $vn), ~q(.succ $vm) => do
      let eq ← equateTm q($d) q(.nat) q($vn) q($vm)
      return q(by as_aux_lemma =>
        introv deq _ vt vu
        obtain ⟨_, rfl, vn, eqt, eqC⟩ := vt.inv_succ
        obtain ⟨_, _, vm, eqt', _⟩ := vu.inv_succ
        have eq := $eq deq (.nat eqt.wf_ctx) vn vm
        exact eqt.trans_tm ((EqTm.cong_succ eq).conv_eq eqC.symm_tp) |>.trans_tm eqt'.symm_tm
      )
    | vT, ~q(.neut $nt _), ~q(.neut $nu _) => do
      let eq ← equateNeutTm q($d) q($nt) q($nu)
      return q(by as_aux_lemma =>
        introv deq vT vt vu
        have ⟨_, nt⟩ := vt.inv_neut
        have ⟨_, nu⟩ := vu.inv_neut
        exact $eq deq nt nu |>.2
      )
    | _, vt, vu =>
      throwError "cannot prove normal terms are equal\
          {Lean.indentExpr vt |>.nest 2}\
        {Lean.indentD "≡?≡"}\
          {Lean.indentExpr vu |>.nest 2}\
        {Lean.indentD "at type"}\
          {Lean.indentExpr vT |>.nest 2}"

partial def equateNeutTm (d : Q(Nat)) (nt nu : Q(Neut $χ)) :
    TypecheckerM Q(∀ {E Γ T U t u l}, $d = Γ.length →
      NeutEqTm E Γ l $nt t T → NeutEqTm E Γ l $nu u U →
      (E ∣ Γ ⊢[l] T ≡ U) ∧ (E ∣ Γ ⊢[l] t ≡ u : T)) := do
  let key := (⟨d⟩, ⟨nt⟩, ⟨nu⟩)
  if let some pf := (← get).equateNeutTm[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with equateNeutTm := st.equateNeutTm.insert key pf }) do
  match nt, nu with
  | ~q(.ax $c _), ~q(.ax $c' _) => do
    let ⟨_⟩ : PLift ($c =Q $c') ←
      if c == c' then pure ⟨.unsafeIntro⟩ else liftM (assertDefEqQ q($c) q($c'))
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨_, _, Ec, _, eqt, eq⟩ := nt.inv_ax
      have ⟨_, _, Ec', _, eqt', eq'⟩ := nu.inv_ax
      cases Ec.symm.trans Ec'
      subst_vars
      have TUeq := eq.trans_tp eq'.symm_tp; refine ⟨TUeq, ?_⟩
      apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
      apply EqTm.conv_eq _ eq.symm_tp
      apply EqTm.refl_tm (eqt.wf_right.conv eq)
    )
  | ~q(.bvar $i), ~q(.bvar $j) => do
    let ij ← equateNat q($i) q($j)
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨_, lk, eqt, eq⟩ := nt.inv_bvar
      have ⟨_, lk', eqt', eq'⟩ := nu.inv_bvar
      subst_vars
      cases lk.tp_uniq lk'
      refine have Aeq := eq.trans_tp eq'.symm_tp; ⟨Aeq, ?_⟩
      apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq Aeq.symm_tp).symm_tm
      apply EqTm.refl_tm eqt.wf_right
    )
  | ~q(.app $k $vA $nf $va), ~q(.app $m _ $nf' $va') => do
    let km ← equateNat k m
    let feq ← equateNeutTm q($d) q($nf) q($nf')
    let aeq ← equateTm q($d) q($vA) q($va) q($va')
    return q(by as_aux_lemma =>
      introv _ nt nu
      have ⟨_, _, _, _, vA, nf, va, eqt, eq⟩ := nt.inv_app
      have ⟨_, _, _, _, vA', nf', va', eqt', eq'⟩ := nu.inv_app
      subst_vars
      have ⟨Peq, feq⟩ := $feq rfl nf nf'
      have ⟨_, _, _, Aeq, Beq⟩ := Peq.inv_pi
      have aeq := $aeq rfl vA va (va'.conv_tp Aeq.symm_tp)
      have Baeq := Beq.subst_eq (EqSb.toSb aeq)
      have TUeq := eq.trans_tp Baeq |>.trans_tp eq'.symm_tp;
      refine ⟨TUeq, ?_⟩
      apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
      apply EqTm.conv_eq _ eq.symm_tp
      exact EqTm.cong_app Beq feq aeq
    )
  | ~q(.fst _ $k' $p), ~q(.fst _ $m' $p') => do
    let km' ← equateNat q($k') q($m')
    let peq ← equateNeutTm q($d) q($p) q($p')
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨_, _, _, _, p, eqt, eq⟩ := nt.inv_fst
      have ⟨_, _, _, _, p', eqt', eq'⟩ := nu.inv_fst
      subst_vars
      have ⟨Seq, peq⟩ := $peq rfl p p'
      have ⟨_, _, _, Aeq, Beq⟩ := Seq.inv_sigma
      have TUeq := eq.trans_tp Aeq |>.trans_tp eq'.symm_tp
      refine ⟨TUeq, ?_⟩
      apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
      apply EqTm.conv_eq _ eq.symm_tp
      gcongr
    )
  | ~q(.snd $k _ $p), ~q(.snd $m _ $p') => do
    let km ← equateNat q($k) q($m)
    let peq ← equateNeutTm q($d) q($p) q($p')
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨_, _, _, _, p, eqt, eq⟩ := nt.inv_snd
      have ⟨_, _, _, _, p', eqt', eq'⟩ := nu.inv_snd
      subst_vars
      have ⟨Seq, peq⟩ := $peq rfl p p'
      have ⟨_, _, _, Aeq, Beq⟩ := Seq.inv_sigma
      refine have TUeq := ?_; ⟨TUeq, ?_⟩
      . apply eq.trans_tp _ |>.trans_tp eq'.symm_tp
        exact Beq.subst_eq (EqSb.toSb (EqTm.cong_fst Aeq Beq peq))
      . apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
        apply EqTm.conv_eq _ eq.symm_tp
        gcongr
    )
  | ~q(.idRec $k $vA $va $cM $vr $nh), ~q(.idRec $m $vA' $va' $cM' $vr' $nh') => do
    let km ← equateNat q($k) q($m)
    let heq ← equateNeutTm q($d) q($nh) q($nh')
    let ⟨Mx, Mxpost⟩ ← forceClos₂Tp
      q($d) q($vA) q(.Id $vA $va (.neut (.bvar $d) $vA)) q($cM)
    let ⟨Mx', Mxpost'⟩ ← forceClos₂Tp
      q($d) q($vA') q(.Id $vA' $va' (.neut (.bvar $d) $vA')) q($cM')
    let Meq ← equateTp q($d + 2) q($Mx) q($Mx')
    let ⟨Mrfl, Mrflpost⟩ ← evalClos₂Tp q($cM) q($va) q(.refl $va)
    let req ← equateTm q($d) q($Mrfl) q($vr) q($vr')
    return q(by as_aux_lemma =>
      introv _ nt nu
      have ⟨_, _, _, _, _, _, vA, va, cM, vr, nh, eqt, eq⟩ := nt.inv_idRec
      have ⟨_, _, _, _, _, _, vA', va', cM', vr', nh', eqt', eq'⟩ := nu.inv_idRec
      subst_vars
      have ⟨eqId, heq⟩ := $heq rfl nh nh'
      have ⟨Aeq, aeq, beq⟩ := eqId.inv_Id
      have Mx := $Mxpost rfl vA (.Id_bvar vA va) cM
      have Mx' := $Mxpost' rfl vA' (.Id_bvar vA' va') cM'
      have Meq := by
        apply $Meq rfl Mx (Mx'.conv_ctx <| Aeq.wf_ctx.eq_self.snoc Aeq.symm_tp |>.snoc _)
        apply EqTp.cong_Id
          (Aeq.symm_tp.subst <| WfSb.wk Aeq.wf_right)
          (aeq.symm_tm.conv_eq Aeq |>.subst <| WfSb.wk Aeq.wf_right)
          (.refl_tm _)
        apply WfTm.bvar (Aeq.wf_ctx.snoc Aeq.wf_right) (.zero ..)
      refine have TUeq := ?_; ⟨TUeq, ?_⟩
      . apply eq.trans_tp _ |>.trans_tp eq'.symm_tp
        apply Meq.subst_eq (EqSb.toSb beq |>.snoc (.Id_bvar aeq.wf_left) (autosubst% heq))
      . apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
        apply EqTm.conv_eq _ eq.symm_tp
        have Mrfl := $Mrflpost cM va (autosubst% ValEqTm.refl va)
        have := by
          apply $req rfl Mrfl vr (vr'.conv_tp _)
          apply Meq.symm_tp.subst_eq (EqSb.toSb aeq.symm_tm |>.snoc (.Id_bvar aeq.wf_left) _)
          apply EqTm.cong_refl aeq.symm_tm |>.conv_eq
          autosubst; gcongr
          exact aeq.wf_right
          exact aeq.symm_tm
        exact EqTm.cong_idRec aeq Meq this beq heq
    )
  | ~q(.emptyRec $cM $ne), ~q(.emptyRec $cM' $ne') => do
    let eeq ← equateNeutTm q($d) q($ne) q($ne')
    let ⟨Mx, Mxpost⟩ ← forceClosTp q($d) q((.empty : Val $χ)) q($cM)
    let ⟨Mx', Mxpost'⟩ ← forceClosTp q($d) q((.empty : Val $χ)) q($cM')
    let Meq ← equateTp q($d + 1) q($Mx) q($Mx')
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨_, _, cM, ne, eqt, eq⟩ := nt.inv_emptyRec
      have ⟨_, _, cM', ne', eqt', eq'⟩ := nu.inv_emptyRec
      have ⟨_, eeq⟩ := $eeq deq ne ne'
      have Mx := $Mxpost deq (.empty eq.wf_ctx) cM
      have Mx' := $Mxpost' deq (.empty eq.wf_ctx) cM'
      have Meq := $Meq (by simp [deq]) Mx Mx'
      refine have TUeq := ?_; ⟨TUeq, ?_⟩
      · exact eq.trans_tp (Meq.subst_eq (EqSb.toSb eeq)) |>.trans_tp eq'.symm_tp
      · apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
        apply EqTm.conv_eq _ eq.symm_tp
        exact EqTm.cong_emptyRec' Meq eeq
    )
  | ~q(.unitRec $cM $vr $nx), ~q(.unitRec $cM' $vr' $nx') => do
    let ueq ← equateNeutTm q($d) q($nx) q($nx')
    let ⟨Mx, Mxpost⟩ ← forceClosTp q($d) q((.unit : Val $χ)) q($cM)
    let ⟨Mx', Mxpost'⟩ ← forceClosTp q($d) q((.unit : Val $χ)) q($cM')
    let Meq ← equateTp q($d + 1) q($Mx) q($Mx')
    let ⟨Mstar, Mstarpost⟩ ← evalClosTp q($cM) q((.star : Val $χ))
    let req ← equateTm q($d) q($Mstar) q($vr) q($vr')
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨_, _, _, cM, vr, nx, eqt, eq⟩ := nt.inv_unitRec
      have ⟨_, _, _, cM', vr', nx', eqt', eq'⟩ := nu.inv_unitRec
      have ⟨_, ueq⟩ := $ueq deq nx nx'
      have Mx := $Mxpost deq (.unit eq.wf_ctx) cM
      have Mx' := $Mxpost' deq (.unit eq.wf_ctx) cM'
      have Meq := $Meq (by simp [deq]) Mx Mx'
      refine have TUeq := ?_; ⟨TUeq, ?_⟩
      · exact eq.trans_tp (Meq.subst_eq (EqSb.toSb ueq)) |>.trans_tp eq'.symm_tp
      · apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
        apply EqTm.conv_eq _ eq.symm_tp
        have Mstar := $Mstarpost cM (.star eq.wf_ctx)
        have req := $req deq Mstar vr
          (vr'.conv_tp (Meq.symm_tp.subst (WfSb.toSb (.star eq.wf_ctx))))
        exact EqTm.cong_unitRec' Meq req ueq
    )
  | ~q(.boolRec $cM $vt $vf $nb), ~q(.boolRec $cM' $vt' $vf' $nb') => do
    let beq ← equateNeutTm q($d) q($nb) q($nb')
    let ⟨Mx, Mxpost⟩ ← forceClosTp q($d) q((.bool : Val $χ)) q($cM)
    let ⟨Mx', Mxpost'⟩ ← forceClosTp q($d) q((.bool : Val $χ)) q($cM')
    let Meq ← equateTp q($d + 1) q($Mx) q($Mx')
    let ⟨Mt, Mtpost⟩ ← evalClosTp q($cM) q((.btrue : Val $χ))
    let teq ← equateTm q($d) q($Mt) q($vt) q($vt')
    let ⟨Mf, Mfpost⟩ ← evalClosTp q($cM) q((.bfalse : Val $χ))
    let feq ← equateTm q($d) q($Mf) q($vf) q($vf')
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨_, _, _, _, cM, vt, vf, nb, eqt, eq⟩ := nt.inv_boolRec
      have ⟨_, _, _, _, cM', vt', vf', nb', eqt', eq'⟩ := nu.inv_boolRec
      have ⟨_, beq⟩ := $beq deq nb nb'
      have Mx := $Mxpost deq (.bool eq.wf_ctx) cM
      have Mx' := $Mxpost' deq (.bool eq.wf_ctx) cM'
      have Meq := $Meq (by simp [deq]) Mx Mx'
      refine have TUeq := ?_; ⟨TUeq, ?_⟩
      · exact eq.trans_tp (Meq.subst_eq (EqSb.toSb beq)) |>.trans_tp eq'.symm_tp
      · apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
        apply EqTm.conv_eq _ eq.symm_tp
        have Mt := $Mtpost cM (.btrue eq.wf_ctx)
        have teq := $teq deq Mt vt
          (vt'.conv_tp (Meq.symm_tp.subst (WfSb.toSb (.btrue eq.wf_ctx))))
        have Mf := $Mfpost cM (.bfalse eq.wf_ctx)
        have feq := $feq deq Mf vf
          (vf'.conv_tp (Meq.symm_tp.subst (WfSb.toSb (.bfalse eq.wf_ctx))))
        exact EqTm.cong_boolRec' Meq teq feq beq
    )
  | ~q(.natRec $cM $vz $cs $nn), ~q(.natRec $cM' $vz' $cs' $nn') => do
    let neq ← equateNeutTm q($d) q($nn) q($nn')
    let ⟨Mx, Mxpost⟩ ← forceClosTp q($d) q((.nat : Val $χ)) q($cM)
    let ⟨Mx', Mxpost'⟩ ← forceClosTp q($d) q((.nat : Val $χ)) q($cM')
    let Meq ← equateTp q($d + 1) q($Mx) q($Mx')
    let ⟨Mz, Mzpost⟩ ← evalClosTp q($cM) q((.zero : Val $χ))
    let zeq ← equateTm q($d) q($Mz) q($vz) q($vz')
    let ⟨Msx, Msxpost⟩ ← evalClosTp q($cM) q(.succ (.neut (.bvar $d) .nat))
    let ⟨sx, sxpost⟩ ← forceClos₂Tm q($d) q((.nat : Val $χ)) q($Mx) q($cs)
    let ⟨sx', sxpost'⟩ ← forceClos₂Tm q($d) q((.nat : Val $χ)) q($Mx') q($cs')
    let seq ← equateTm q($d + 2) q($Msx) q($sx) q($sx')
    return q(by as_aux_lemma =>
      introv deq nt nu
      have ⟨M, _, _, _, cM, vz, cs, nn, eqt, eq⟩ := nt.inv_natRec
      have ⟨_, _, _, _, cM', vz', cs', nn', eqt', eq'⟩ := nu.inv_natRec
      have ⟨_, neq⟩ := $neq deq nn nn'
      have Mx := $Mxpost deq (.nat eq.wf_ctx) cM
      have Mx' := $Mxpost' deq (.nat eq.wf_ctx) cM'
      have Meq := $Meq (by simp [deq]) Mx Mx'
      refine have TUeq := ?_; ⟨TUeq, ?_⟩
      · exact eq.trans_tp (Meq.subst_eq (EqSb.toSb neq)) |>.trans_tp eq'.symm_tp
      · apply eqt.trans_tm _ |>.trans_tm (eqt'.conv_eq TUeq.symm_tp).symm_tm
        apply EqTm.conv_eq _ eq.symm_tp
        have Mz := $Mzpost cM (.zero eq.wf_ctx)
        have zeq := $zeq deq Mz vz
          (vz'.conv_tp (Meq.symm_tp.subst (WfSb.toSb (.zero eq.wf_ctx))))
        have ΓNM := (eq.wf_ctx.snoc (.nat eq.wf_ctx)).snoc Mx.wf_tp
        have hstep_sb : WfSb E ((M, l) :: (.nat, 0) :: Γ) Expr.natStepSb ((.nat, 0) :: Γ) := by
          apply WfSb.snoc
          · exact autosubst% WfSb.ofRen ΓNM eq.wf_ctx ((WfRen.wk ..).comp (WfRen.wk ..))
          · exact .nat eq.wf_ctx
          · exact autosubst% (WfTm.succ (WfTm.bvar ΓNM (.succ _ (.zero ..))))
        have xNat := NeutEqTm.bvar ΓNM (.succ _ (.zero ..))
        simp only [List.length_cons, Nat.zero_add, Nat.add_one_sub_one, ← deq] at xNat
        have Msx : ValEqTp E ((M, l) :: (.nat, 0) :: Γ) l $Msx (M.subst Expr.natStepSb) :=
          autosubst% ($Msxpost (cM.wk (.nat eq.wf_ctx) |>.wk Mx.wf_tp)
            (ValEqTm.succ (ValEqTm.neut_tm (.nat ΓNM) xNat)))
        have sx := $sxpost deq (.nat eq.wf_ctx) Mx cs
        have sx' := ($sxpost' deq (.nat eq.wf_ctx) Mx' cs').conv_ctx
          ((EqCtx.refl eq.wf_ctx |>.snoc (.refl_tp (.nat eq.wf_ctx))).snoc Meq.symm_tp)
        have seq := $seq (by simp [deq]) Msx sx (sx'.conv_tp (Meq.symm_tp.subst hstep_sb))
        exact EqTm.cong_natRec' Mx.wf_tp Meq zeq seq neq
    )
  | nt, nu =>
    throwError "cannot prove neutral terms are equal\
        {Lean.indentExpr nt |>.nest 2}\
      {Lean.indentD "≡?≡"}\
        {Lean.indentExpr nu |>.nest 2}"
end

end SynthLean
