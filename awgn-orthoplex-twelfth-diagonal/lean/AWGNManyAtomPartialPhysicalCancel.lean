import AWGNManyAtomRetunedRooms
import AWGNManyAtomFullPhysicalCancel

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 8600000 in
theorem moving_many_atom_partial_physical_cancel {a h b d : Nat}
    (E : Fin h→Fin d→R) (V : Fin b→Fin d→R)
    (EI : CoordinateIndependent (joinVectors E V))
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ : Nat→R) (z : Nat→Fin b→R)
    (κp : ∀ t,0<κ t) (ap : ∀ t i,0<α t i) (zp : ∀ t i,0<z t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (VL : ∀ i j,RealConverges (fun t=>z t i*B t i j) (V i j))
    (x : Fin d→R) (c : Fin b→R) (cp : ∀ i,0<c i)
    (anti : x=(fun j=> -(coordinates V c j)))
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (x j))
    (room : ∀ j i,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(κ t*α t i))≤B) :
    ∃ J : Nat,∃ α' : Nat→Fin a→R,∃ β : Nat→Fin b→R,
      (∀ t i,0<α' t i ∧ α (t+J) i≤2*α' t i ∧ α' t i≤2*α (t+J) i) ∧
      (∀ t i,0<β t i) ∧ (∀ i,RealConverges (fun t=>κ (t+J)*β t i/z (t+J) i) (c i)) ∧
      let X := fun t j=>coordinates (A (t+J)) (α' t) j+coordinates (B (t+J)) (β t) j
      (∀ t i,dot (joinVectors E V i) (X t)=0) ∧
      ∀ j,RealConverges (fun t=>κ (t+J)*X t j) 0 := by
  let C := fun t=>joinVectors (fun i=>coordinates (A t) (D t i)) (fun i j=>z t i*B t i j)
  let P := fun t j=>κ t*coordinates (A t) (α t) j
  let c0 : Fin (h+b)→R := Fin.addCases (fun _=>0) c
  have CL i j : RealConverges (fun t=>C t i j) (joinVectors E V i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>C t i j) (joinVectors E V i j)) ?_ ?_ i
    · intro i;simpa only [C,joinVectors,Fin.addCases_left] using EL i j
    · intro i;simpa only [C,joinVectors,Fin.addCases_right] using VL i j
  have rep : coordinates (joinVectors E V) c0=(fun j=> -(x j)) := by
    funext j
    rw [coordinates,AwgnFieldProjection.finSum_partition (m:=h) (k:=b)]
    simp only [c0,joinVectors,Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
    have E := congrFun anti j
    change x j= -(finSum (fun i=>c i*V i j)) at E
    grind only
  obtain ⟨J,u,uL,uOrth,uZero⟩ := moving_independent_probe_cancel C (joinVectors E V) P x c0
    EI CL xL rep
  let uA := fun t i=>u t (Fin.castAdd b i)
  let uB := fun t i=>u t (Fin.natAdd h i)
  have lA i : RealConverges (fun t=>uA t i) 0 := by simpa only [uA,c0,Fin.addCases_left] using uL (Fin.castAdd b i)
  have lB i : RealConverges (fun t=>uB t i) (c i) := by simpa only [uB,c0,Fin.addCases_right] using uL (Fin.natAdd h i)
  obtain ⟨JB,HB⟩ := general_finite_common_tail (fun t j=>0<uB t j) (fun j=>limit_strict_positive_eventually (lB j) (cp j))
  let cor := fun t i=>finSum (fun j=>uA t j*D (t+J) j i)/κ (t+J)
  obtain ⟨_,JA,HA⟩ := many_atom_correction_positive (fun t=>κ (t+J)) (fun t=>α (t+J))
    (fun t=>D (t+J)) uA (fun t=>κp _) (fun t=>ap _) lA (fun j i=>by
      obtain ⟨B,B0,N,Nb⟩ := room j i
      exact ⟨B,B0,N,fun t ht=>Nb _ (by omega)⟩)
  let T := JB+JA
  let α' := fun t i=>α ((t+T)+J) i+cor (t+T) i
  let β := fun t i=>uB (t+T) i*z ((t+T)+J) i/κ ((t+T)+J)
  have shift t : t+(T+J)=(t+T)+J := by omega
  have pB t i : 0<uB (t+T) i := HB _ (by dsimp [T];omega) i
  have aBox : ∀ t i,0<α' t i ∧ α (t+(T+J)) i≤2*α' t i ∧ α' t i≤2*α (t+(T+J)) i := by
    intro t i
    rw [shift]
    have E : t+T=t+JB+JA := by dsimp [T];omega
    simpa only [E,α',cor] using HA (t+JB) i
  have βp : ∀ t i,0<β t i := fun t i=>(dual_positive_quantities_nonzero _ _ (mul_pos (pB t i) (zp _ _)) (κp _)).2.2.2
  have βL : ∀ i,RealConverges (fun t=>κ (t+(T+J))*β t i/z (t+(T+J)) i) (c i) := by
    intro i
    have eq t : κ (t+(T+J))*β t i/z (t+(T+J)) i=uB (t+T) i := by
      rw [shift]
      have κN : κ ((t+T)+J)≠0 := by have H:=κp ((t+T)+J);grind only
      have zN : z ((t+T)+J) i≠0 := by have H:=zp ((t+T)+J) i;grind only
      have E := div_mul_cancel (a:=uB (t+T) i*z ((t+T)+J) i) κN
      have L := div_mul_cancel (a:=1) zN
      dsimp only [β]
      grind only
    simpa only [eq] using convergence_after_common_tail _ _ (lB i) T
  let X := fun t j=>coordinates (A (t+(T+J))) (α' t) j+coordinates (B (t+(T+J))) (β t) j
  have scale t j : κ (t+(T+J))*X t j=P (t+T+J) j+coordinates (C (t+T+J)) (u (t+T)) j := by
    dsimp only [X]
    rw [shift]
    let l := t+T
    have κN : κ (l+J)≠0 := by have H:=κp (l+J);grind only
    have D0 i : κ (l+J)*cor l i=finSum (fun j=>uA l j*D (l+J) j i) := by
      dsimp only [cor]
      have G := div_mul_cancel (a:=finSum (fun j=>uA l j*D (l+J) j i)) κN
      grind only
    have A0 : κ (l+J)*coordinates (A (l+J)) (α' t) j=
        κ (l+J)*coordinates (A (l+J)) (α (l+J)) j+
          finSum (fun i=>uA l i*coordinates (A (l+J)) (D (l+J) i) j) := by
      have Eq : (fun i=>κ (l+J)*((α (l+J) i+cor l i)*A (l+J) i j))=
          (fun i=>(κ (l+J)*α (l+J) i*A (l+J) i j)+finSum (fun o=>uA l o*(D (l+J) o i*A (l+J) i j))) := by
        funext i
        have H := D0 i
        have e : (fun o=>uA l o*(D (l+J) o i*A (l+J) i j))=
            (fun o=>A (l+J) i j*(uA l o*D (l+J) o i)) := by funext o;grind only
        rw [e,AwgnFieldProjection.finSum_scale]
        grind only
      unfold coordinates
      rw [←AwgnFieldProjection.finSum_scale,←AwgnFieldProjection.finSum_scale]
      change finSum (fun i=>κ (l+J)*((α (l+J) i+cor l i)*A (l+J) i j))=_
      rw [Eq,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_swap]
      congr 1
      · exact congrArg finSum (funext (fun i=>by grind only))
      · congr 1
        funext i
        rw [AwgnFieldProjection.finSum_scale]
    have B0 : κ (l+J)*coordinates (B (l+J)) (β t) j=
        finSum (fun i=>uB l i*(z (l+J) i*B (l+J) i j)) := by
      rw [coordinates,←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      have E := div_mul_cancel (a:=uB l i*z (l+J) i) κN
      dsimp only [β,l]
      grind only
    have E0 : coordinates (C (l+J)) (u l) j=
      finSum (fun i=>uA l i*coordinates (A (l+J)) (D (l+J) i) j)+
        finSum (fun i=>uB l i*(z (l+J) i*B (l+J) i j)) := by
      rw [coordinates,AwgnFieldProjection.finSum_partition (m:=h) (k:=b)]
      simp only [C,joinVectors,Fin.addCases_left,Fin.addCases_right,uA,uB]
    dsimp only [P]
    change κ (l+J)*(coordinates (A (l+J)) (α' t) j+coordinates (B (l+J)) (β t) j)=
      κ (l+J)*coordinates (A (l+J)) (α (l+J)) j+coordinates (C (l+J)) (u l) j
    rw [show ∀ a b c:R,a*(b+c)=a*b+a*c by intros;grind only,A0,B0,E0]
    grind only
  refine ⟨T+J,α',β,aBox,βp,βL,?_,?_⟩
  · intro t i
    change dot (joinVectors E V i) (X t)=0
    have H := uOrth (t+T) i
    have lhs : (fun j=>κ (t+(T+J))*X t j)=(fun j=>P (t+T+J) j+coordinates (C (t+T+J)) (u (t+T)) j) := funext (scale t)
    rw [←lhs,dot_scale_right_real] at H
    have K := κp (t+(T+J))
    have N := div_mul_cancel (a:=1) (show κ (t+(T+J))≠0 by grind only)
    have M := congrArg (fun z:R=>z*(1/κ (t+(T+J)))) H
    grind only
  · intro j
    change RealConverges (fun t=>κ (t+(T+J))*X t j) 0
    simpa only [scale] using convergence_after_common_tail _ _ (uZero j) T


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
