import AWGNScaledProofRelativeLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg div_mul_cancel)

set_option maxHeartbeats 5500000 in
theorem eighth_coupled_line_score_routes {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (EI : CoordinateIndependent E)
    (U V P Q QB : Nat→Fin (h+1)→R) (F Rf : Nat→Fin k→Fin (h+1)→R)
    (w z : Nat→R) (K W Z : R) (p q : Fin (h+1)→R) (f : Fin k→Fin (h+1)→R)
    (w0 : ∀ t,0≤w t) (z0 : ∀ t,0≤z t) (W0 : 0≤W) (Z0 : 0≤Z)
    (wL : RealConverges w W) (zL : RealConverges z Z)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>z t*Q t j) (q j))
    (qbL : ∀ j,RealConverges (fun t=>z t*QB t j) (q j))
    (pn : ∀ i,dot (E i) p=0) (qn : ∀ i,dot (E i) q=0)
    (fn : ∀ i j,dot (E j) (f i)=0)
    (pp : W=0→0<dot p p) (qp : Z=0→0<dot q q)
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (rL : ∀ i j,RealConverges (fun t=>Rf t i j) (f i j))
    (UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K)
    (VF : ∀ i,RelativeScoreTail (fun t=>dot (V t) (F t i)) (fun t=>dot (QB t) (F t i)) K)
    (UFcap : ∀ t i,dot (U t) (F t i)≤K)
    (UF : ∀ i,∃ e a : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤a t) ∧ RealConverges e 0 ∧ RealConverges a 0 ∧
      ∀ t,realAbs (w t*(dot (U t) (F t i)-dot (P t) (Rf t i)))≤e t*(w t*(K-dot (U t) (F t i)))+a t) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (F t))) ∨
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (F t)) ∨
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (F t)) ∨
    (W=0 ∧ Z=0 ∧ dot p q<0 ∧ ∀ i j,f i j=0) := by
  have UFn i : RealConverges (fun t=>w t*dot (U t) (F t i)) (dot p (f i)) := by
    obtain ⟨e,a,e0,a0,eL,aL,err⟩ := UF i
    have L := limit_dot _ _ _ _ pL (rL i)
    have E : (fun t=>dot (fun j=>w t*P t j) (Rf t i))=(fun t=>w t*dot (P t) (Rf t i)) :=
      funext (fun t=>by rw [dot_scale_left_real])
    rw [E] at L
    exact scaled_raw_dot_limit_of_relative_chip _ _ _ _ _ _ _ _ w0 wL L (fun t=>UFcap t i)
      e0 a0 eL aL err
  have pPol (hw : W=0) i : dot p (f i)≤0 := by
    apply compact_zero_scale_dot_polar (fun t=>dot (U t) (F t i)) w K _ w0
    · rw [←hw];exact wL
    · exact fun t=>UFcap t i
    · exact UFn i
  have qPol (hz : Z=0) i : dot q (f i)≤0 :=
    normalized_relative_pair_score_nonpositive _ QB (fun t=>F t i) z (fun _=>1) K Z 1 q (f i)
      (VF i) z0 (fun _=>by grind only) zL (limit_const 1) (by rw [hz,AwgnFieldToolkit.zero_mul])
      qbL (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using fL i j)
  have pB (wp : 0<W) j : RealConverges (fun t=>P t j) (p j/W) :=
    recovery_limit_when_weight_positive _ _ _ _ wp wL (pL j)
  have qB (zp : 0<Z) j : RealConverges (fun t=>Q t j) (q j/Z) :=
    recovery_limit_when_weight_positive _ _ _ _ zp zL (qL j)
  have normDiv (x : Fin (h+1)→R) (C : R) (j : Fin h)
      (H : dot (E j) x=0) : dot (E j) (fun l=>x l/C)=0 := by
    have Eq : (fun l=>x l/C)=(fun l=>(1/C)*x l) := by funext l;grind only
    rw [Eq,dot_scale_right_real,H,AwgnFieldToolkit.mul_zero]
  have pbScore (wp : 0<W) i : RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K := by
    have P := recovery_limit_when_weight_positive _ _ _ _ wp wL (UFn i)
    have PR := limit_dot _ _ _ _ (pB wp) (fL i)
    have E : dot (fun j=>p j/W) (f i)=dot p (f i)/W := by
      have Y : (fun j=>p j/W)=(fun j=>(1/W)*p j) := by funext j;grind only
      rw [Y,dot_scale_left_real];grind only
    rw [E] at PR
    exact relative_score_tail_from_common_limit _ _ _ _ (fun t=>UFcap t i) P PR
  have qbScore (zp : 0<Z) i : RelativeScoreTail (fun t=>dot (V t) (F t i)) (fun t=>dot (Q t) (F t i)) K := by
    have PL j : RealConverges (fun t=>QB t j) (q j/Z) :=
      recovery_limit_when_weight_positive _ _ _ _ zp zL (qbL j)
    have P := relative_score_tail_limit (VF i) (limit_dot _ _ _ _ PL (fL i))
    exact relative_score_tail_from_common_limit _ _ _ _ (VF i).1 P (limit_dot _ _ _ _ (qB zp) (fL i))
  have scale (x : Fin (h+1)→R) (C : R) : (fun j=>x j/C)=(fun j=>(1/C)*x j) := by
    funext j;grind only
  by_cases wb : 0<W
  · by_cases zb : 0<Z
    · exact Or.inl (two_bounded_macros_one_transverse_line_clique E EI U V P Q F (fun j=>p j/W) (fun j=>q j/Z) f K
        (pB wb) (qB zb) fL (fun j=>normDiv q Z j (qn j)) fn UV (pbScore wb) (qbScore zb))
    · have ZZ : Z=0 := by grind only
      have C : dot p q≤0 := normalized_relative_pair_score_nonpositive _ P Q w z K W Z p q UV
        w0 z0 wL zL (by rw [ZZ,AwgnFieldToolkit.mul_zero]) pL qL
      have pq : dot q (fun j=>p j/W)≤0 := by
        rw [scale,dot_scale_right_real,dot_comm q p]
        have H:=mul_nonneg (le_of_lt (inverse_positive_of_positive _ wb)) (show 0≤ -(dot p q) by grind only)
        grind only
      exact Or.inr (Or.inl (bounded_macro_finite_polar_line_full_edges E EI U P F (fun j=>p j/W) q q f K
        (pB wb) fL (fun i=>normDiv p W i (pn i)) qn fn (by have H:=qp ZZ;grind only) pq (qPol ZZ) (pbScore wb)))
  · have WW : W=0 := by grind only
    by_cases zb : 0<Z
    · have C : dot p q≤0 := normalized_relative_pair_score_nonpositive _ P Q w z K W Z p q UV
        w0 z0 wL zL (by rw [WW,AwgnFieldToolkit.zero_mul]) pL qL
      have pq : dot p (fun j=>q j/Z)≤0 := by
        rw [scale,dot_scale_right_real]
        have H:=mul_nonneg (le_of_lt (inverse_positive_of_positive _ zb)) (show 0≤ -(dot p q) by grind only)
        grind only
      exact Or.inr (Or.inr (Or.inl (bounded_macro_finite_polar_line_full_edges E EI V Q F (fun j=>q j/Z) p p f K
        (qB zb) fL (fun i=>normDiv q Z i (qn i)) pn fn (by have H:=pp WW;grind only) pq (pPol WW) (qbScore zb))))
    · have ZZ : Z=0 := by grind only
      have C : dot p q≤0 := normalized_relative_pair_score_nonpositive _ P Q w z K W Z p q UV
        w0 z0 wL zL (by rw [WW,AwgnFieldToolkit.zero_mul]) pL qL
      obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E EI
      have singleDot (x y : Fin 1→R) : dot x y=x 0*y 0 := by
        unfold dot
        rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      have pp' : 0<D p 0*D p 0 := by rw [←singleDot,pres _ _ pn];exact pp WW
      have qp' : 0<D q 0*D q 0 := by rw [←singleDot,pres _ _ qn];exact qp ZZ
      have pq : D p 0*D q 0≤0 := by rw [←singleDot,pres _ _ pn];exact C
      have N : D p 0*D q 0≠0 := by by_cases H : D p 0=0 <;> grind only
      have PQ : D p 0*D q 0<0 := by grind only
      have ff i : D (f i) 0=0 := by
        have aa : D p 0 *D (f i) 0≤0 := by rw [←singleDot,pres _ _ pn];exact pPol WW i
        have bb : D q 0 *D (f i) 0≤0 := by rw [←singleDot,pres _ _ qn];exact qPol ZZ i
        have M := mul_nonneg (show 0≤ -(D p 0*D (f i) 0) by grind only)
          (show 0≤ -(D q 0*D (f i) 0) by grind only)
        by_cases H : 0<D (f i) 0
        · have J := AwgnFieldToolkit.mul_pos (show 0< -(D p 0*D q 0) by grind only) (AwgnFieldToolkit.mul_pos H H)
          grind only
        · by_cases H' : D (f i) 0=0
          · exact H'
          · have J := AwgnFieldToolkit.mul_pos (show 0< -(D p 0*D q 0) by grind only)
              (AwgnFieldToolkit.mul_pos (show 0< -(D (f i) 0) by grind only) (show 0< -(D (f i) 0) by grind only))
            grind only
      refine Or.inr (Or.inr (Or.inr ⟨WW,ZZ,by rw [←pres _ _ pn,singleDot];exact PQ,fun i j=>?_⟩))
      have D0 : dot (f i) (f i)=0 := by rw [←pres _ _ (fn i),singleDot,ff i,AwgnFieldToolkit.zero_mul]
      exact AwgnFieldProjection.dot_self_eq_zero _ D0 j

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
