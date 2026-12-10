import AWGNEighthSingletonTwoPlaneSelectors
import AWGNBoundedMacroTwoPolars

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

set_option maxHeartbeats 4200000 in
theorem eighth_two_macros_exterior_singleton_dispatch {h k : Nat}
    (E : Fin h→Fin (h+2)→R) (Ei : CoordinateIndependent E)
    (U V P Q : Nat→Fin (h+2)→R) (F : Nat→Fin k→Fin (h+2)→R)
    (w u : Nat→R) (A B K : R) (p q e : Fin (h+2)→R) (z : Fin k→Fin (h+2)→R)
    (A0 : 0≤A) (B0 : 0≤B) (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t)
    (wl : RealConverges w A) (ul : RealConverges u B)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>u t*Q t j) (q j))
    (zL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (pn : ∀ j,dot (E j) p=0) (qn : ∀ j,dot (E j) q=0) (zn : ∀ i j,dot (E j) (z i)=0)
    (pMass : A+coordSize p=1) (qMass : B+coordSize q=1)
    (UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K)
    (VF : ∀ i,RelativeScoreTail (fun t=>dot (V t) (F t i)) (fun t=>dot (Q t) (F t i)) K) 
    (Y : Nat→Fin (h+2)→R) (y : Nat→R)
    (y0 : ∀ t,0≤y t) (yL : RealConverges y 0)
    (eL : ∀ j,RealConverges (fun t=>y t*Y t j) (e j))
    (en : ∀ j,dot (E j) e=0) (ep : 0<dot e e)
    (UY : RelativeScoreTail (fun t=>dot (U t) (Y t)) (fun t=>dot (P t) (Y t)) K)
    (VY : RelativeScoreTail (fun t=>dot (V t) (Y t)) (fun t=>dot (Q t) (Y t)) K)
    (FY : ∀ i t,dot (F t i) (Y t)≤K) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (F t))) ∨
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (F t)) ∨
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (F t)) ∨
    (0<A ∧ B=0 ∧ dot q e<0 ∧
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*q j+b*e j=0) ∧
      dot e p=0 ∧ (∀ i,dot e (z i)=0)) ∨
    (A=0 ∧ 0<B ∧ dot p e<0 ∧
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*e j=0) ∧
      dot e q=0 ∧ (∀ i,dot e (z i)=0)) ∨
    (A=0 ∧ B=0 ∧ 0<dot p p ∧ 0<dot q q ∧
      dot p q≤0 ∧ dot p e≤0 ∧ dot q e≤0 ∧ ∀ i,dot p (z i)≤0 ∧ dot q (z i)≤0 ∧ dot e (z i)≤0) := by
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
  have epol i : dot e (z i)≤0 :=
    projected_polar_from_diverging_anchor Y (fun t=>F t i) y e (z i) K y0 yL eL (zL i)
      (fun t=>by rw [dot_comm];exact FY i t)
  have ey (I J : Nat→Fin (h+2)→R) (a : Fin (h+2)→R)
      (aL : ∀ j,RealConverges (fun t=>J t j) (a j))
      (r : RelativeScoreTail (fun t=>dot (I t) (Y t)) (fun t=>dot (J t) (Y t)) K) : dot e a≤0 :=
    compact_relative_polar_with_finite _ Y J y K e a
      (relative_score_tail_swap _ _ _ _ _ r) y0 yL eL aL
  have epair (I J : Nat→Fin (h+2)→R) (v : Nat→R) (a : Fin (h+2)→R)
      (v0 : ∀ t,0≤v t) (vl : RealConverges v 0)
      (aL : ∀ j,RealConverges (fun t=>v t*J t j) (a j))
      (r : RelativeScoreTail (fun t=>dot (I t) (Y t)) (fun t=>dot (J t) (Y t)) K) : dot a e≤0 :=
    normalized_relative_pair_score_nonpositive _ J Y v y K 0 0 a e r v0 y0 vl yL
      (by grind only) aL eL
  have mixed (I J O D : Nat→Fin (h+2)→R) (v : Nat→R)
      (a r : Fin (h+2)→R) (rn : ∀ j,dot (E j) r=0) (an : ∀ j,dot (E j) a=0)
      (rp : 0<dot r r) (v0 : ∀ t,0≤v t) (vl : RealConverges v 0)
      (rL : ∀ j,RealConverges (fun t=>v t*D t j) (r j))
      (aL : ∀ j,RealConverges (fun t=>O t j) (a j))
      (IJ : RelativeScoreTail (fun t=>dot (J t) (I t)) (fun t=>dot (D t) (O t)) K)
      (IY : RelativeScoreTail (fun t=>dot (I t) (Y t)) (fun t=>dot (O t) (Y t)) K)
      (JY : RelativeScoreTail (fun t=>dot (J t) (Y t)) (fun t=>dot (D t) (Y t)) K)
      (IF : ∀ i,RelativeScoreTail (fun t=>dot (I t) (F t i)) (fun t=>dot (O t) (F t i)) K)
      (JF : ∀ i,RelativeScoreTail (fun t=>dot (J t) (F t i)) (fun t=>dot (D t) (F t i)) K) :
      HasTargetDotEdges (k+1) (fun t=>Fin.cases (I t) (F t)) ∨
      (dot r e<0 ∧ (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*r j+b*e j=0) ∧
         dot e a=0 ∧ ∀ i,dot e (z i)=0) := by
    let Z : Fin (k+1)→Fin (h+2)→R := Fin.cases a z
    let W : Fin 2→Fin (h+2)→R := Fin.cases r (fun _ : Fin 1=>e)
    have Wn i : ∀ j,dot (E j) (W i)=0 := Fin.cases rn (fun _=>en) i
    have Zn i : ∀ j,dot (E j) (Z i)=0 := Fin.cases an zn i
    have RE := epair J D v r v0 vl rL JY
    have ra := compact_relative_polar_with_finite _ D O v K r a IJ v0 vl rL aL
    have ea := ey I O a aL IY
    have rz := polar D J v r vl v0 rL JF
    have Wpol i j : dot (W i) (Z j)≤0 := by
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · exact ra
      · exact rz j
      · exact ea
      · exact epol j
    by_cases Wi : CoordinateIndependent W
    · left
      apply exterior_singleton_independent_polar_selector E Ei _ Z W Zn Wn Wi
      · intro i j ne
        revert ne
        refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
        · exact fun H=>False.elim (H rfl)
        · exact fun _=>RE
        · exact fun _=>(dot_comm e r).symm ▸ RE
        · exact fun H=>False.elim (H (congrArg Fin.succ (Subsingleton.elim i j)))
      · exact Wpol
      · exact bounded_insert_score_limits I O F a z K aL zL IF
    · right
      obtain ⟨neg,x,y,xp,yp,eq⟩ := dependent_nonacute_two_rays W
        (fun i=>Fin.cases rp (fun _=>ep) i)
        (by change dot e r≤0;rw [dot_comm];exact RE) Wi
      have EZ j : dot e (Z j)=0 := by
        have rr := Wpol 0 j
        have ee := Wpol (0:Fin 1).succ j
        change dot r (Z j)≤0 at rr
        change dot e (Z j)≤0 at ee
        have id : (fun i=>x*r i+y*e i)=(fun _=>0) := funext eq
        have s := congrArg (fun v=>dot v (Z j)) id
        rw [dot_add_left_real,dot_scale_left_real,dot_scale_left_real,dot_comm (fun _=>0),
          AwgnFieldProjection.dot_zero_right] at s
        by_cases H : dot e (Z j)=0
        · exact H
        · have aa := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt xp) (show 0≤ -(dot r (Z j)) by grind only)
          have bb := AwgnFieldToolkit.mul_pos yp (show 0< -(dot e (Z j)) by grind only)
          grind only
      exact ⟨by rw [dot_comm];exact neg,⟨x,y,xp,yp,eq⟩,EZ 0,fun i=>EZ i.succ⟩
  by_cases ap : 0<A
  · obtain ⟨aL,an⟩ := recover p A w P ap wl pL pn
    by_cases bp : 0<B
    · left
      obtain ⟨bL,bn⟩ := recover q B u Q bp ul qL qn
      let Z : Fin (k+2)→Fin (h+2)→R := Fin.cases (fun j=>p j/A) (Fin.cases (fun j=>q j/B) z)
      have ZN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases an (Fin.cases bn zn) i
      have cross := relative_score_tail_limit UV (limit_dot _ _ _ _ aL bL)
      have rev := relative_score_tail_limit (relative_score_tail_swap _ _ _ _ _ UV) (limit_dot _ _ _ _ bL aL)
      apply exterior_singleton_two_plane_selector E Ei _ Z e ZN en ep
      · intro i
        exact Fin.cases (ey U P _ aL UY) (Fin.cases (ey V Q _ bL VY) epol) i
      · intro i j
        refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
        · exact fun H=>False.elim (H rfl)
        · refine Fin.cases (fun _=>cross) (fun j _=>relative_score_tail_limit (UF j) (limit_dot _ _ _ _ aL (zL j))) j
        · refine Fin.cases (fun _=>rev) (fun i _=>?_ ) i
          simpa only [Fin.cases_zero,Fin.cases_succ,Z,dot_comm (F _ i) (U _),dot_comm (z i) (fun j=>p j/A)] using
            relative_score_tail_limit (UF i) (limit_dot _ _ _ _ aL (zL i))
        · intro neq
          exact bounded_insert_score_limits V Q F _ z K bL zL VF i j (fun e=>neq (congrArg Fin.succ e))
    · have bz : B=0 := by grind only
      have uz : RealConverges u 0 := by rwa [←bz]
      rcases mixed U V P Q u _ q qn an (nonzero B q bz qMass) u0 uz qL aL
        (relative_score_tail_swap _ _ _ _ _ UV) UY VY UF VF with win|⟨neg,bal,er,Fer⟩
      · exact Or.inr (Or.inl win)
      · right;right;right;left
        refine ⟨ap,bz,neg,bal,?_,Fer⟩
        have R := congrArg (fun t:R=>A*t) er
        have L : (fun j=>A*(p j/A))=p := by
          funext j
          have H:=AwgnFieldToolkit.div_mul_cancel (a:=p j) (show A≠0 by grind only)
          grind only
        rw [←L,dot_scale_right_real,er,AwgnFieldToolkit.mul_zero]
  · have az : A=0 := by grind only
    have wz : RealConverges w 0 := by rwa [←az]
    by_cases bp : 0<B
    · obtain ⟨bL,bn⟩ := recover q B u Q bp ul qL qn
      rcases mixed V U Q P w _ p pn bn (nonzero A p az pMass) w0 wz pL bL UV VY UY VF UF
        with win|⟨neg,bal,er,Fer⟩
      · exact Or.inr (Or.inr (Or.inl win))
      · right;right;right;right;left
        refine ⟨az,bp,neg,bal,?_,Fer⟩
        have L : (fun j=>B*(q j/B))=q := by
          funext j
          have H:=AwgnFieldToolkit.div_mul_cancel (a:=q j) (show B≠0 by grind only)
          grind only
        rw [←L,dot_scale_right_real,er,AwgnFieldToolkit.mul_zero]
    · have bz : B=0 := by grind only
      have uz : RealConverges u 0 := by rwa [←bz]
      right;right;right;right;right
      exact ⟨az,bz,nonzero A p az pMass,nonzero B q bz qMass,
        normalized_relative_pair_score_nonpositive _ P Q w u K 0 0 p q UV w0 u0 wz uz (by grind only) pL qL,
        epair U P w p w0 wz pL UY,epair V Q u q u0 uz qL VY,
        fun i=>⟨polar P U w p wz w0 pL UF i,polar Q V u q uz u0 qL VF i,epol i⟩⟩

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
