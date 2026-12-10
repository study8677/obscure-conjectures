import AWGNEighthMergedOneLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

theorem compact_relative_polar_with_finite {d : Nat}
    (U : Nat→R) (P Q : Nat→Fin d→R) (w : Nat→R) (K : R) (p q : Fin d→R)
    (r : RelativeScoreTail U (fun t=>dot (P t) (Q t)) K)
    (w0 : ∀ t,0≤w t) (wL : RealConverges w 0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>Q t j) (q j)) :
    dot p q≤0 :=
  normalized_relative_pair_score_nonpositive U P Q w (fun _=>1) K 0 1 p q r w0
    (fun _=>by grind only) wL (limit_const 1) (by grind only) pL
    (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using qL j)

theorem relative_score_tail_swap {d : Nat} (U V P Q : Nat→Fin d→R) (K : R) :
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K →
    RelativeScoreTail (fun t=>dot (V t) (U t)) (fun t=>dot (Q t) (P t)) K := by
  have E : (fun t=>dot (V t) (U t))=(fun t=>dot (U t) (V t)) := funext (fun _=>dot_comm _ _)
  have F : (fun t=>dot (Q t) (P t))=(fun t=>dot (P t) (Q t)) := funext (fun _=>dot_comm _ _)
  rw [E,F]
  exact id

theorem bounded_insert_score_limits {d k : Nat}
    (U P : Nat→Fin d→R) (F : Nat→Fin k→Fin d→R)
    (x : Fin d→R) (z : Fin k→Fin d→R) (K : R)
    (xL : ∀ j,RealConverges (fun t=>P t j) (x j))
    (zL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (UX : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K) :
    ∀ i j : Fin (k+1),i≠j→RealConverges (fun t=>dot (Fin.cases (U t) (F t) i) (Fin.cases (U t) (F t) j))
      (dot (Fin.cases x z i) (Fin.cases x z j)) := by
  have C i := relative_score_tail_limit (UX i) (limit_dot _ _ _ _ xL (zL i))
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · exact fun H=>False.elim (H rfl)
  · exact fun _=>C j
  · intro _
    simpa only [Fin.cases_zero,Fin.cases_succ,dot_comm (F _ i) (U _),dot_comm (z i) x] using C i
  · exact fun _=>limit_dot _ _ _ _ (zL i) (zL j)

set_option maxHeartbeats 2800000 in
theorem two_macro_common_two_plane_dispatch {h k : Nat}
    (E : Fin h→Fin (h+2)→R) (Ei : CoordinateIndependent E)
    (U V P Q : Nat→Fin (h+2)→R) (F : Nat→Fin k→Fin (h+2)→R)
    (w u : Nat→R) (A B K : R) (p q : Fin (h+2)→R) (z : Fin k→Fin (h+2)→R)
    (A0 : 0≤A) (B0 : 0≤B) (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t)
    (wl : RealConverges w A) (ul : RealConverges u B)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>u t*Q t j) (q j))
    (zL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (pn : ∀ j,dot (E j) p=0) (qn : ∀ j,dot (E j) q=0) (zn : ∀ i j,dot (E j) (z i)=0)
    (pMass : A+coordSize p=1) (qMass : B+coordSize q=1)
    (UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K)
    (VF : ∀ i,RelativeScoreTail (fun t=>dot (V t) (F t i)) (fun t=>dot (Q t) (F t i)) K) :
    HasTargetDotEdges k (fun t=>Fin.cases (U t) (Fin.cases (V t) (F t))) ∨
    HasTargetDotEdges k (fun t=>Fin.cases (U t) (F t)) ∨
    HasTargetDotEdges k (fun t=>Fin.cases (V t) (F t)) ∨
    HasTargetDotEdges k F ∨
    (A=0 ∧ B=0 ∧ dot q p<0 ∧
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) ∧ ∀ i,dot p (z i)=0) := by
  obtain ⟨D,pres,ind⟩ := fixed_normal_subspace_dot_compression E Ei
  have recover (r : Fin (h+2)→R) (l : R) (v : Nat→R) (R' : Nat→Fin (h+2)→R)
      (lp : 0<l) (vl : RealConverges v l) (RL : ∀ j,RealConverges (fun t=>v t*R' t j) (r j))
      (rn : ∀ j,dot (E j) r=0) :
      (∀ j,RealConverges (fun t=>R' t j) (r j/l)) ∧ (∀ j,dot (E j) (fun i=>r i/l)=0) := by
    refine ⟨fun j=>recovery_limit_when_weight_positive _ _ _ _ lp vl (RL j),?_⟩
    have C : (fun j=>r j/l)=(fun j=>(1/l)*r j) := by
      funext j
      have L := AwgnFieldToolkit.div_mul_cancel (a:=1) (show l≠0 by grind only)
      have J := AwgnFieldToolkit.div_mul_cancel (a:=r j) (show l≠0 by grind only)
      grind only
    intro j;rw [C,dot_scale_right_real,rn,AwgnFieldToolkit.mul_zero]
  have polar (RR I : Nat→Fin (h+2)→R) (v : Nat→R) (r : Fin (h+2)→R)
      (vl : RealConverges v 0) (v0 : ∀ t,0≤v t) (RL : ∀ j,RealConverges (fun t=>v t*RR t j) (r j))
      (H : ∀ i,RelativeScoreTail (fun t=>dot (I t) (F t i)) (fun t=>dot (RR t) (F t i)) K) :
      ∀ i,dot r (z i)≤0 := fun i=>compact_relative_polar_with_finite _ RR (fun t=>F t i) v K r (z i)
        (H i) v0 vl RL (zL i)
  have nonzero (C : R) (r : Fin (h+2)→R) (cz : C=0) (m : C+coordSize r=1) :
      0<dot r r := centroid_heavy_self_positive _ (by simpa only [cz,AwgnFieldToolkit.zero_add] using m)
  have mix (I J O RR : Nat→Fin (h+2)→R) (v : Nat→R) (a r : Fin (h+2)→R)
      (v0 : ∀ t,0≤v t) (vl : RealConverges v 0)
      (RL : ∀ j,RealConverges (fun t=>v t*RR t j) (r j))
      (aL : ∀ j,RealConverges (fun t=>O t j) (a j))
      (an : ∀ j,dot (E j) a=0) (rn : ∀ j,dot (E j) r=0) (rp : 0<dot r r)
      (IJ : RelativeScoreTail (fun t=>dot (J t) (I t)) (fun t=>dot (RR t) (O t)) K)
      (IF : ∀ i,RelativeScoreTail (fun t=>dot (I t) (F t i)) (fun t=>dot (O t) (F t i)) K)
      (JF : ∀ i,RelativeScoreTail (fun t=>dot (J t) (F t i)) (fun t=>dot (RR t) (F t i)) K) :
      HasTargetDotEdges k (fun t=>Fin.cases (I t) (F t)) := by
    let Z : Fin (k+1)→Fin (h+2)→R := Fin.cases a z
    have ZN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases an zn i
    apply nonacute_from_polar_to_halfspace _ (fun i=>D (Z i)) (D r)
    · rwa [pres _ _ rn]
    · intro i
      rw [pres _ _ rn]
      refine Fin.cases ?_ (polar RR J v r vl v0 RL JF) i
      exact compact_relative_polar_with_finite _ RR O v K r a IJ v0 vl RL aL
    · intro i j neq
      rw [pres _ _ (ZN i)]
      exact bounded_insert_score_limits I O F a z K aL zL IF i j neq
  by_cases ap : 0<A
  · obtain ⟨aL,an⟩ := recover p A w P ap wl pL pn
    by_cases bp : 0<B
    · left
      obtain ⟨bL,bn⟩ := recover q B u Q bp ul qL qn
      let Z : Fin (k+2)→Fin (h+2)→R := Fin.cases (fun j=>p j/A) (Fin.cases (fun j=>q j/B) z)
      have ZN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases an (Fin.cases bn zn) i
      have cross := relative_score_tail_limit UV (limit_dot _ _ _ _ aL bL)
      have rev := relative_score_tail_limit (relative_score_tail_swap _ _ _ _ _ UV) (limit_dot _ _ _ _ bL aL)
      apply two_bounded_macros_two_plane _ (fun i=>D (Z i))
      intro i j
      rw [pres _ _ (ZN i)]
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · exact fun H=>False.elim (H rfl)
      · refine Fin.cases (fun _=>cross) (fun j _=>relative_score_tail_limit (UF j) (limit_dot _ _ _ _ aL (zL j))) j
      · refine Fin.cases (fun _=>rev) (fun i _=>?_ ) i
        simpa only [Fin.cases_zero,Fin.cases_succ,Z,dot_comm (F _ i) (U _),dot_comm (z i) (fun j=>p j/A)] using
          relative_score_tail_limit (UF i) (limit_dot _ _ _ _ aL (zL i))
      · intro neq
        exact bounded_insert_score_limits V Q F _ z K bL zL VF i j (fun e=>neq (congrArg Fin.succ e))
    · right;left
      have uz : RealConverges u 0 := by rwa [show B=0 by grind only] at ul
      exact mix U V P Q u _ q u0 uz qL aL an qn (nonzero B q (by grind only) qMass)
        (relative_score_tail_swap _ _ _ _ _ UV) UF VF
  · have az : A=0 := by grind only
    have wz : RealConverges w 0 := by simpa only [az] using wl
    by_cases bp : 0<B
    · right;right;left
      obtain ⟨bL,bn⟩ := recover q B u Q bp ul qL qn
      exact mix V U Q P w _ p w0 wz pL bL bn pn (nonzero A p az pMass) UV VF UF
    · have bz : B=0 := by grind only
      have uz : RealConverges u 0 := by simpa only [bz] using ul
      let W : Fin 2→Fin (h+2)→R := Fin.cases p (fun _ : Fin 1=>q)
      have Wn i : ∀ j,dot (E j) (W i)=0 := Fin.cases pn (fun _=>qn) i
      have normPair :
          dot p q≤0 := normalized_relative_pair_score_nonpositive _ P Q w u K 0 0 p q UV w0 u0 wz uz (by grind only) pL qL
      by_cases hi : CoordinateIndependent W
      · right;right;right;left
        apply two_independent_polar_directions_two_plane F (fun i=>D (z i)) (fun i=>D (W i))
          (ind W Wn hi)
        · intro i j ne
          rw [pres _ _ (Wn i)]
          revert ne
          refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
          · exact fun H=>False.elim (H rfl)
          · exact fun _=>normPair
          · intro _;change dot q p≤0;rw [dot_comm];exact normPair
          · exact fun H=>False.elim (H (congrArg Fin.succ (Subsingleton.elim i j)))
        · intro i j
          rw [pres _ _ (Wn i)]
          exact Fin.cases (polar P U w p wz w0 pL UF j) (fun _=>polar Q V u q uz u0 qL VF j) i
        · intro i j _
          rw [pres _ _ (zn i)]
          exact limit_dot _ _ _ _ (zL i) (zL j)
      · right;right;right;right
        obtain ⟨neg,a,b,ap,bp,eq⟩ := dependent_nonacute_two_rays W
          (fun i=>Fin.cases (nonzero A p az pMass) (fun _=>nonzero B q bz qMass) i)
          (by change dot q p≤0;rw [dot_comm];exact normPair) hi
        refine ⟨az,bz,neg,⟨a,b,ap,bp,eq⟩,fun i=>?_⟩
        have H0 := polar P U w p wz w0 pL UF i
        have H1 := polar Q V u q uz u0 qL VF i
        have Le : (fun j=>a*p j+b*q j)=(fun _=>0) := funext eq
        have Z := congrArg (fun x=>dot x (z i)) Le
        rw [dot_add_left_real,dot_scale_left_real,dot_scale_left_real,dot_comm (fun _=>0),
          AwgnFieldProjection.dot_zero_right] at Z
        by_cases C : dot p (z i)=0
        · exact C
        · have H := AwgnFieldToolkit.mul_pos ap (show 0< -(dot p (z i)) by grind only)
          have B := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt bp) (show 0≤ -(dot q (z i)) by grind only)
          grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
