import AWGNMacroScoreTransfer
import AWGNOwnRowsCompactProfiles
import AWGNSelectedPairBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

def RelativeScoreTail (U P : Nat→R) (K : R) : Prop :=
  (∀ t,U t≤K) ∧ ∃ a b : Nat→R,
    (∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧ RealConverges b 0 ∧
    (∀ t,realAbs (U t-P t)≤a t*(K-U t)+b t)

theorem relative_score_tail_limit {U P : Nat→R} {K L : R}
    (E : RelativeScoreTail U P K) (H : RealConverges P L) : RealConverges U L := by
  obtain ⟨cap,a,b,a0,b0,aL,bL,err⟩ := E
  exact raw_score_limit_of_projected K L aL bL a0 b0 cap H err

theorem normalized_relative_pair_score_nonpositive {d : Nat}
    (U : Nat→R) (P Q : Nat→Fin d→R) (w z : Nat→R) (K W Z : R) (p q : Fin d→R)
    (E : RelativeScoreTail U (fun t=>dot (P t) (Q t)) K)
    (w0 : ∀ t,0≤w t) (z0 : ∀ t,0≤z t)
    (wL : RealConverges w W) (zL : RealConverges z Z) (zero : W*Z=0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>z t*Q t j) (q j)) :
    dot p q≤0 := by
  obtain ⟨cap,a,b,a0,b0,aL,bL,err⟩ := E
  have V := limit_dot _ _ _ _ pL qL
  have Eq : (fun t=>dot (fun j=>w t*P t j) (fun j=>z t*Q t j))=
      (fun t=>(w t*z t)*dot (P t) (Q t)) := by
    funext t
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  rw [Eq] at V
  have L := limit_mul _ _ _ _ wL zL
  rw [zero] at L
  exact normalized_projected_score_nonpositive K _ aL bL
    (fun t=>AwgnFieldToolkit.mul_nonneg (w0 t) (z0 t)) L cap V err

theorem line_dot_product {d : Nat} (x : Fin d→R) (p q : R) :
    dot (fun j=>p*x j) (fun j=>q*x j)=dot x x*p*q := by
  rw [dot_scale_left_real,dot_scale_right_real]
  grind only

set_option maxHeartbeats 1400000 in
/-- The two compact macro projections and all finite receivers have limits
on a common line. This theorem does not assume anything about the scales
of the two macros relative to one another. -/
theorem two_macro_shared_line_routes {d f : Nat}
    (U V P Q : Nat→Fin d→R) (X Y : Nat→Fin f→Fin d→R)
    (K : R) (w z : Nat→R) (A B a b : R) (x : Fin d→R) (c : Fin f→R)
    (xp : 0<dot x x) (A0 : 0≤A) (B0 : 0≤B)
    (w0 : ∀ t,0≤w t) (z0 : ∀ t,0≤z t) (wL : RealConverges w A) (zL : RealConverges z B)
    (aN : A=0→a≠0) (bN : B=0→b≠0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (a*x j))
    (qL : ∀ j,RealConverges (fun t=>z t*Q t j) (b*x j))
    (xL : ∀ i j,RealConverges (fun t=>X t i j) (c i*x j))
    (yL : ∀ i j,RealConverges (fun t=>Y t i j) (c i*x j))
    (UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K)
    (UX : ∀ i,RelativeScoreTail (fun t=>dot (U t) (X t i)) (fun t=>dot (P t) (Y t i)) K)
    (VX : ∀ i,RelativeScoreTail (fun t=>dot (V t) (X t i)) (fun t=>dot (Q t) (Y t i)) K) :
    let h : Fin (f+2)→R := Fin.cases (a/A) (Fin.cases (b/B) c)
    let raw : Nat→Fin (f+2)→Fin d→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (X t))
    ((0<A ∧ 0<B) ∧
      (∀ i j,i≠j→RealConverges (fun t=>dot (raw t i) (raw t j)) (dot x x*h i*h j))) ∨
    (0<A ∧ B=0 ∧ (∀ i,dot x x*(a/A)*c i≥0) ∧
      (∀ i,RealConverges (fun t=>dot (U t) (X t i)) (dot x x*(a/A)*c i)) ∧
      (∀ i j,0≤dot x x*c i*c j)) ∨
    (A=0 ∧ 0<B ∧ (∀ i,dot x x*(b/B)*c i≥0) ∧
      (∀ i,RealConverges (fun t=>dot (V t) (X t i)) (dot x x*(b/B)*c i)) ∧
      (∀ i j,0≤dot x x*c i*c j)) ∨
    (A=0 ∧ B=0 ∧ a*b<0 ∧ ∀ i,c i=0) := by
  intro h raw
  have recovery (W : Nat→R) (C c : R) (S : Nat→Fin d→R)
      (Wl : RealConverges W C) (Cp : 0<C)
      (L : ∀ j,RealConverges (fun t=>W t*S t j) (c*x j)) j :
      RealConverges (fun t=>S t j) (c/C*x j) := by
    have H := recovery_limit_when_weight_positive _ _ _ _ Cp Wl (L j)
    have CN : C≠0 := by grind only
    have E : (c/C*x j)*C=c*x j := by have J:=AwgnFieldToolkit.div_mul_cancel (a:=c) CN;grind only
    have EQ := AwgnFieldToolkit.div_mul_cancel (a:=c*x j) CN
    have CR := AwgnFieldToolkit.div_mul_cancel (a:=1) CN
    have T := congrArg (fun v:R=>v*(1/C)) (EQ.trans E.symm)
    have H' : c*x j/C=c/C*x j := by grind only
    rwa [H'] at H
  have rawL (S T : Nat→Fin d→R) (V : Nat→R) (i j : R)
      (sl : ∀ l,RealConverges (fun t=>S t l) (i*x l))
      (tl : ∀ l,RealConverges (fun t=>T t l) (j*x l))
      (E : RelativeScoreTail V (fun t=>dot (S t) (T t)) K) :
      RealConverges V (dot x x*i*j) := by
    apply relative_score_tail_limit E
    rw [←line_dot_product x i j]
    exact limit_dot _ _ _ _ sl tl
  have pol (W Z : R) (w z : Nat→R) (i j : R) (S T : Nat→Fin d→R) (V : Nat→R)
      (hW : RealConverges w W) (hZ : RealConverges z Z) (e : W*Z=0)
      (w0 : ∀ t,0≤w t) (z0 : ∀ t,0≤z t)
      (Sl : ∀ l,RealConverges (fun t=>w t*S t l) (i*x l))
      (Tl : ∀ l,RealConverges (fun t=>z t*T t l) (j*x l))
      (E : RelativeScoreTail V (fun t=>dot (S t) (T t)) K) : dot x x*i*j≤0 := by
    rw [←line_dot_product x i j]
    exact normalized_relative_pair_score_nonpositive V S T w z K W Z _ _ E w0 z0 hW hZ e Sl Tl
  have xy i j : RealConverges (fun t=>(1:R)*Y t i j) (c i*x j) := by
    simpa only [Lean.Grind.Semiring.one_mul] using yL i j
  have AF (Az : A=0) i : dot x x*a*c i≤0 :=
    pol A 1 w (fun _=>1) a (c i) P (fun t=>Y t i) _ wL (limit_const 1) (by rw [Az];grind only)
      w0 (fun _=>by grind only) pL (xy i) (UX i)
  have BF (Bz : B=0) i : dot x x*b*c i≤0 :=
    pol B 1 z (fun _=>1) b (c i) Q (fun t=>Y t i) _ zL (limit_const 1) (by rw [Bz];grind only)
      z0 (fun _=>by grind only) qL (xy i) (VX i)
  have AB (e : A*B=0) : dot x x*a*b≤0 := pol A B w z a b P Q _ wL zL e w0 z0 pL qL UV
  have csg (a : R) (an : a≠0) (p : ∀ i,dot x x*a*c i≤0) :
      (∀ i,a*c i≤0) ∧ (∀ i j,0≤dot x x*c i*c j) := by
    have sg i : a*c i≤0 := by
      by_cases H : a*c i≤0
      · exact H
      · have K := AwgnFieldToolkit.mul_pos xp (show 0<a*c i by grind only)
        have E := p i
        grind only
    refine ⟨sg,fun i j=>?_⟩
    by_cases Ap : 0<a
    · have g (i : Fin f) : 0≤ -(c i) := by
        by_cases H : 0≤ -(c i)
        · exact H
        · have W := AwgnFieldToolkit.mul_pos Ap (show 0<c i by grind only)
          have E := sg i
          grind only
      have J := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt xp) (g i)) (g j)
      grind only
    · have Ap' : 0< -a := by grind only
      have g (i : Fin f) : 0≤c i := by
        by_cases H : 0≤c i
        · exact H
        · have W := AwgnFieldToolkit.mul_pos Ap' (show 0< -(c i) by grind only)
          have E := sg i
          grind only
      exact AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt xp) (g i)) (g j)
  have mixed (a b : R) (bn : b≠0) (ab : dot x x*a*b≤0)
      (bc : ∀ i,dot x x*b*c i≤0) (D : R) (Dp : 0<D) i : 0≤dot x x*(a/D)*c i := by
    have DD : (a/D)*D=a := AwgnFieldToolkit.div_mul_cancel (by grind only)
    have E := bc i
    by_cases bp : 0<b
    · have ai : 0≤ -(a/D) := by
        by_cases H : 0≤ -(a/D)
        · exact H
        · have J := AwgnFieldToolkit.mul_pos (show 0<a/D by grind only) Dp
          have K := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos xp bp) (show 0<a by grind only)
          grind only
      have ci : 0≤ -(c i) := by
        by_cases H : 0≤ -(c i)
        · exact H
        · have K := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos xp bp) (show 0<c i by grind only)
          grind only
      have K := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt xp) ai) ci
      grind only
    · have bp' : 0< -b := by grind only
      have ai : 0≤a/D := by
        by_cases H : 0≤a/D
        · exact H
        · have J := AwgnFieldToolkit.mul_pos (show 0< -(a/D) by grind only) Dp
          have K := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos xp bp') (show 0< -a by grind only)
          grind only
      have ci : 0≤c i := by
        by_cases H : 0≤c i
        · exact H
        · have K := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos xp bp') (show 0< -(c i) by grind only)
          grind only
      exact AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt xp) ai) ci
  by_cases Ap : 0<A <;> by_cases Bp : 0<B
  · left
    refine ⟨⟨Ap,Bp⟩,?_⟩
    have UP i := rawL P (fun t=>Y t i) (fun t=>dot (U t) (X t i)) _ _
      (recovery w A a P wL Ap pL) (yL i) (UX i)
    have VP i := rawL Q (fun t=>Y t i) (fun t=>dot (V t) (X t i)) _ _
      (recovery z B b Q zL Bp qL) (yL i) (VX i)
    have UQ := rawL P Q (fun t=>dot (U t) (V t)) _ _
      (recovery w A a P wL Ap pL) (recovery z B b Q zL Bp qL) UV
    have rev (S T : Nat→Fin d→R) (a b : R)
        (H : RealConverges (fun t=>dot (S t) (T t)) (dot x x*a*b)) :
        RealConverges (fun t=>dot (T t) (S t)) (dot x x*b*a) := by
      have F : (fun t=>dot (T t) (S t))=(fun t=>dot (S t) (T t)) := by funext t;rw [dot_comm]
      rwa [F,show dot x x*b*a=dot x x*a*b by grind only]
    intro i j
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · exact fun h=>False.elim (h rfl)
      · exact Fin.cases (fun _=>UQ) (fun i _=>UP i) j
    · refine Fin.cases ?_ (fun j=>?_) j
      · exact Fin.cases (fun _=>rev U V _ _ UQ) (fun i _=>rev U (fun t=>X t i) _ _ (UP i)) i
      · refine Fin.cases ?_ (fun i=>?_) i
        · exact Fin.cases (fun h=>False.elim (h rfl)) (fun j _=>VP j) j
        · refine Fin.cases (fun _=>rev V (fun t=>X t i) _ _ (VP i)) (fun j _=>?_) j
          change RealConverges (fun t=>dot (X t i) (X t j)) (dot x x*c i*c j)
          rw [←line_dot_product x (c i) (c j)]
          exact limit_dot _ _ _ _ (xL i) (xL j)
  · have Bz : B=0 := by grind only
    have AB0 := AB (by rw [Bz,AwgnFieldToolkit.mul_zero])
    exact Or.inr (Or.inl ⟨Ap,Bz,mixed a b (bN Bz) AB0 (BF Bz) A Ap,
      fun i=>rawL P (fun t=>Y t i) _ _ _ (recovery w A a P wL Ap pL) (yL i) (UX i),
      (csg b (bN Bz) (BF Bz)).2⟩)
  · have Az : A=0 := by grind only
    have AB0 := AB (by rw [Az,AwgnFieldToolkit.zero_mul])
    have BA0 : dot x x*b*a≤0 := by grind only
    exact Or.inr (Or.inr (Or.inl ⟨Az,Bp,mixed b a (aN Az) BA0 (AF Az) B Bp,
      fun i=>rawL Q (fun t=>Y t i) _ _ _ (recovery z B b Q zL Bp qL) (yL i) (VX i),
      (csg a (aN Az) (AF Az)).2⟩))
  · have Az : A=0 := by grind only
    have Bz : B=0 := by grind only
    have AB0 := AB (by rw [Az,AwgnFieldToolkit.zero_mul])
    have aN := aN Az
    have bN := bN Bz
    have ab : a*b<0 := by
      by_cases h : a*b<0
      · exact h
      · by_cases hz : a*b=0
        · have H := AwgnFieldToolkit.div_mul_cancel (a:=1) aN
          have J := congrArg (fun x:R=>(1/a)*x) hz
          grind only
        · have X := AwgnFieldToolkit.mul_pos xp (show 0<a*b by grind only)
          grind only
    refine Or.inr (Or.inr (Or.inr ⟨Az,Bz,ab,fun i=>?_⟩))
    have ac := (csg a aN (AF Az)).1 i
    have bc := (csg b bN (BF Bz)).1 i
    have E := AwgnFieldToolkit.mul_nonneg (show 0≤ -(a*c i) by grind only) (show 0≤ -(b*c i) by grind only)
    by_cases h : c i=0
    · exact h
    · have P : 0<c i*c i := by
        by_cases G : 0<c i
        · exact AwgnFieldToolkit.mul_pos G G
        · have J := AwgnFieldToolkit.mul_pos (show 0< -(c i) by grind only) (show 0< -(c i) by grind only)
          grind only
      have K := AwgnFieldToolkit.mul_pos (show 0< -(a*b) by grind only) P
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
