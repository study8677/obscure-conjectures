import OddPolygonCandidate
import CapSharedExclude

namespace A359009.OddPolygonNoShared
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open RadicalPower AnchorIntersections SharedAnchorSigns AlternatingPolygonPower
open OddPolygonCandidate
open CapSharedExclude (half half_add)
open CapLabelPermutation (sorted permute)

theorem indexed_any (P : Int→Completion×Completion) (j : Nat) :
    Pts (half P) j=circleZ P (2*(j:Int)) := CapSharedExclude.indexed P j

theorem point_eq_any (P : Int→Completion×Completion) (j : Nat) :
    Pts P j=point P (j:Int) := CapAlternatingExclude.point_eq P j

theorem normalized_shared_impossible (n : Nat) (N3 : 3≤n) (Odd : n%2=1) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P ((n:Int)+(n:Int))=(-1,0)) (S : ∀ j,0<j→j<((n:Int)+(n:Int))→0<(P j).2)
    (b c : Nat) (C : Candidate n (Pts (half P)) (0,b) (0,c)) : False := by
  let V := Pts (half P)
  have ⟨B0,Bn⟩ := C.1
  have ⟨C0,Cn⟩ := C.2.1
  change 0<b at B0
  change b<n at Bn
  change 0<c at C0
  change c<n at Cn
  have BC : b≠c := fun E=>C.2.2.1 (by rw [E])
  have vb : V b=circleZ P (2*(b:Int)) := indexed_any P b
  have vc : V c=circleZ P (2*(c:Int)) := indexed_any P c
  have v0 : V 0=circleZ P 0 := rfl
  have IU (k : Nat) : norm (V k)=1 := U (2*(2*(k:Int)))
  have Ineq (k l : Nat) (K : k<n) (L : l<n) (N : k≠l) : V k≠V l := by
    have halfUnit : ∀ i, normSq (half P i).1 (half P i).2=1 := fun i=>U (2*i)
    have hO : half P 0=(1,0) := O
    have pos (d : Int) (D : 0<d) (E : d<n) : 0<(half P d).2 := S (2*d) (by omega) (by omega)
    intro F
    rcases Nat.lt_or_gt_of_ne N with E|E
    · have D : point (half P) (l:Int)-point (half P) (k:Int)=0 := by
        rw [←point_eq_any,←point_eq_any]
        change V l-V k=0
        rw [←F]
        grind
      rw [diff_factor _ hO (half_add P A) halfUnit] at D
      rcases no_zero_divisors _ _ D with D|D
      · have T : norm (ofPair (half P ((l:Int)+k)))=1 := halfUnit _
        rw [D] at T
        change (0:Completion)*0+0*0=1 at T
        grind
      · have T := congrArg ComplexPair.im D
        change 2*(half P ((l:Int)-k)).2=0 at T
        have E := mul_pos (show (0:Completion)<2 by grind) (pos ((l:Int)-k) (by omega) (by omega))
        grind
    · have D : point (half P) (k:Int)-point (half P) (l:Int)=0 := by
        rw [←point_eq_any,←point_eq_any]
        change V k-V l=0
        rw [F]
        grind
      rw [diff_factor _ hO (half_add P A) halfUnit] at D
      rcases no_zero_divisors _ _ D with D|D
      · have T : norm (ofPair (half P ((k:Int)+l)))=1 := halfUnit _
        rw [D] at T
        change (0:Completion)*0+0*0=1 at T
        grind
      · have T := congrArg ComplexPair.im D
        change 2*(half P ((k:Int)-l)).2=0 at T
        have E := mul_pos (show (0:Completion)<2 by grind) (pos ((k:Int)-l) (by omega) (by omega))
        grind
  let x := V 0+V 0
  let y := twiceMeet (V 0) (V b) (V c)
  have XY : x≠y := Ne.symm (twiceMeet_ne_anchor _ _ _ (IU 0)
    (Ineq 0 b (by omega) Bn (by omega)) (Ineq 0 c (by omega) Cn (by omega)))
  have Rz (z : Pt) (Zv : Power V (0,b) z=0) (Zw : Power V (0,c) z=0) : z=x∨z=y := by
    have N : V 0+V b-V 0-V c≠0 := by
      intro E
      exact Ineq b c Bn Cn BC (by grind)
    exact CirclePairUniqueness.at_most_two _ _ _ _ x y z N XY
      (SharedAnchorArcBlock.residual_left (V 0) (V b)) (twice_on_first _ _ _ (IU 0) (IU c)) Zv
      (SharedAnchorArcBlock.residual_left (V 0) (V c)) (twice_on_second _ _ _ (IU 0) (IU b)) Zw
  have forbid (k : Label) (K : Valid n k) (Kb : k≠(0,b)) (Kc : k≠(0,c))
      (Opp : Power V k x*Power V k y<0) : False := by
    obtain ⟨_,_,_,p,q,PQ,Pb,Pc,Qb,Qc,NoCut⟩ := C
    have R := NoCut k K Kb Kc
    rcases Rz p Pb Pc with P|P <;> rcases Rz q Qb Qc with Q|Q
    · exact PQ (P.trans Q.symm)
    · rw [P,Q] at R
      exact R Opp
    · rw [P,Q,CommSemiring.mul_comm] at R
      exact R Opp
    · exact PQ (P.trans Q.symm)
  have W := shared_anchor_witness P n b c O H A U (fun e E1 E2=>S e E1 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at W
  rw [←v0,←vb,←vc] at W
  rcases W with ⟨v,V0,Vn,DI,T⟩|⟨v,V0,Vn,DJ,T⟩
  · let w := v.toNat
    have eq : (w:Int)=v := by unfold w; omega
    have Wn : w<n := by omega
    have W0 : w≠0 := by omega
    have BW : b≠w := by omega
    rw [←eq,←indexed_any P w] at T
    change residual (V b) (V w) x*residual (V b) (V w) y<0 at T
    have Kw := sorted_valid b w Bn Wn BW
    have fst : (sorted b w).1≠0 := by unfold sorted; split <;> dsimp <;> omega
    exact forbid (sorted b w) Kw (fun E=>fst (congrArg Prod.fst E))
      (fun E=>fst (congrArg Prod.fst E)) (by rwa [sorted_power,sorted_power])
  · let w := v.toNat
    have eq : (w:Int)=v := by unfold w; omega
    have Wn : w<n := by omega
    have W0 : w≠0 := by omega
    have CW : c≠w := by omega
    rw [←eq,←indexed_any P w] at T
    change residual (V c) (V w) x*residual (V c) (V w) y<0 at T
    have Kw := sorted_valid c w Cn Wn CW
    have fst : (sorted c w).1≠0 := by unfold sorted; split <;> dsimp <;> omega
    exact forbid (sorted c w) Kw (fun E=>fst (congrArg Prod.fst E))
      (fun E=>fst (congrArg Prod.fst E)) (by rwa [sorted_power,sorted_power])
theorem shared_impossible (n : Nat) (N3 : 3≤n) (Odd : n%2=1) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P ((n:Int)+(n:Int))=(-1,0)) (S : ∀ j,0<j→j<((n:Int)+(n:Int))→0<(P j).2)
    (k l : Label) (C : Candidate n (Pts (half P)) k l)
    (u : Nat) (K : u=k.1∨u=k.2) (L : u=l.1∨u=l.2) : False := by
  let f := rotate n (-(u:Int))
  have m (a : Label) (B : Valid n a) (E : u=a.1∨u=a.2) : ∃ j,permute f a=(0,j) := by
    obtain ⟨a,b⟩ := a
    have ⟨A0,B0⟩ := B
    change a<b at A0
    change b<n at B0
    have u0 : f u=0 := by
      unfold f rotate idx
      have H' : (u:Int)+ -(u:Int)=0 := by omega
      rw [H']
      rfl
    change u=a∨u=b at E
    rcases E with E|E
    · have I := (rotate_perm n (by omega) (-(u:Int))).inj a b (by omega) B0
      have J : f a=0 := E ▸ u0
      have N : f b≠0 := by intro Q; exact (by omega : a≠b) (I (J.trans Q.symm))
      refine ⟨f b,?_⟩
      change sorted (f a) (f b)=(0,f b)
      rw [J]
      exact ite_eq_left (show 0<f b by omega)
    · have I := (rotate_perm n (by omega) (-(u:Int))).inj a b (by omega) B0
      have J : f b=0 := E ▸ u0
      have N : f a≠0 := by intro Q; exact (by omega : a≠b) (I (Q.trans J.symm))
      refine ⟨f a,?_⟩
      change sorted (f a) (f b)=(0,f a)
      rw [J]
      exact ite_eq_right (show ¬f a<0 by omega)
  obtain ⟨b,B⟩ := m k C.1 K
  obtain ⟨c,D⟩ := m l C.2.1 L
  have R : Candidate n (Pts (half P)) (permute f k) (permute f l) :=
    candidate_rotate n (by omega) (half P) (half_add P A) (fun i=>U (2*i))
      (show half P n=(-1,0) from (by unfold half; rw [show (2:Int)*n=(n:Int)+n by omega]; exact H))
      (-(u:Int)) k l C
  rw [B,D] at R
  exact normalized_shared_impossible n N3 Odd P O A U H S b c R

end A359009.OddPolygonNoShared
