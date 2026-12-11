import AWGNIndependentPolarProjection
import AWGNScaledRowAsymptoticReceiver
import AWGNWeightedSiteProfileLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_le finSum_zero CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 2900000 in
/-- For an independent nonacute frame, a vector in its span that is polar
to every frame vector has nonpositive frame coordinates. -/
theorem nonacute_polar_coordinates_nonpositive {n d : Nat}
    (V : Fin n→Fin d→R) (c : Fin n→R) (VI : CoordinateIndependent V)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (pol : ∀ i,dot (V i) (coordinates V c)≤0) :
    ∀ i,c i≤0 := by
  classical
  let p := fun i=>if 0<c i then c i else 0
  let q := fun i=>if 0<c i then 0 else -(c i)
  have p0 i : 0≤p i := by dsimp [p];split <;> grind only
  have q0 i : 0≤q i := by dsimp [q];split <;> grind only
  have sep i : p i*q i=0 := by dsimp [p,q];split <;> grind only
  have eq i : c i=p i-q i := by dsimp [p,q];split <;> grind only
  let x := coordinates V p
  let y := coordinates V q
  have u1 : dot x (coordinates V c)≤0 := by
    rw [dot_comm x, show x=coordinates V p from rfl, AwgnFieldProjection.dot_coordinates]
    have H := finSum_le (fun i=>p i*dot (coordinates V c) (V i)) (fun _=>0) (fun i=>by
      rw [dot_comm]
      have E := mul_le_mul_of_nonneg_left (pol i) (p0 i)
      simpa only [AwgnFieldToolkit.mul_zero] using E)
    rwa [finSum_zero] at H
  have u2 : dot x y≤0 := by
    rw [show y=coordinates V q from rfl, AwgnFieldProjection.dot_coordinates]
    have H := finSum_le (fun i=>q i*dot x (V i)) (fun _=>0) (fun i=>by
      rw [dot_comm x,show x=coordinates V p from rfl,AwgnFieldProjection.dot_coordinates,←AwgnFieldProjection.finSum_scale]
      have T := finSum_le (fun j=>q i*(p j*dot (V i) (V j))) (fun _=>0) (fun j=>by
        by_cases e : i=j
        · subst j
          have E:=sep i
          grind only
        · have E:=mul_le_mul_of_nonneg_left (off i j e) (mul_nonneg (q0 i) (p0 j))
          grind only)
      rwa [finSum_zero] at T)
    rwa [finSum_zero] at H
  have z : dot x (coordinates V c)=dot x x-dot x y := by
    rw [show x=coordinates V p from rfl,show y=coordinates V q from rfl,
      AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_coordinates,
      ←AwgnFieldProjection.finSum_sub]
    congr 1
    funext j
    have H:=eq j
    grind only
  have ip : dot x x=0 := by
    have H := AwgnFieldProjection.dot_self_nonneg x
    grind only
  have zp : ∀ i,p i=0 := VI p (AwgnFieldProjection.dot_self_eq_zero x ip)
  intro i
  have H:=zp i
  dsimp [p] at H
  split at H <;> grind only

set_option maxHeartbeats 2300000 in
/-- An unused polar frame vector is orthogonal to every occupied generator
in the nonnegative representation of the opposite direction. -/
theorem nonacute_polar_unused_orthogonal {n d : Nat}
    (V : Fin n→Fin d→R) (c : Fin n→R) (c0 : ∀ i,0≤c i)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (pol : ∀ i,0≤dot (V i) (coordinates V c))
    (i j : Fin n) (hz : c i=0) (hp : 0<c j) :
    dot (V i) (V j)=0 := by
  have ne : i≠j := by intro e;subst j;grind only
  let p := fun k=> -(c k*dot (V i) (V k))
  have p0 k : 0≤p k := by
    by_cases e : i=k
    · subst k;dsimp [p];rw [hz];grind only
    · have P := mul_le_mul_of_nonneg_left (off i k e) (c0 k)
      dsimp [p];grind only
  have H : finSum p≤0 := by
    have E := pol i
    rw [AwgnFieldProjection.dot_coordinates] at E
    have Q : p=(fun k=>(0:R)-c k*dot (V i) (V k)) := by funext k;dsimp [p];grind only
    rw [Q,AwgnFieldProjection.finSum_sub,finSum_zero]
    grind only
  have J := nonnegative_finSum_term_le p p0 j
  have Z := p0 j
  have F : p j=0 := by grind only
  have B := off i j ne
  by_cases z : dot (V i) (V j)=0
  · exact z
  · have T := mul_pos hp (show 0< -(dot (V i) (V j)) by grind only)
    dsimp [p] at F
    grind only

set_option maxHeartbeats 1800000 in
theorem nonacute_polar_full_negative_cone {n : Nat}
    (V : Fin n→Fin n→R) (x : Fin n→R) (VI : CoordinateIndependent V)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (pol : ∀ i,dot (V i) x≤0) :
    ∃ c : Fin n→R,(∀ i,0≤c i) ∧ x=(fun j=> -(coordinates V c j)) ∧
      ∀ i j,c i=0→0<c j→dot (V i) (V j)=0 := by
  obtain ⟨a,ha⟩ := AwgnFieldProjection.basis_spans V VI x
  have pa i : dot (V i) (coordinates V a)≤0 := by rw [ha];exact pol i
  have sign := nonacute_polar_coordinates_nonpositive V a VI off pa
  let c := fun i=> -(a i)
  have c0 i : 0≤c i := by dsimp [c];have h:=sign i;grind only
  have nx : coordinates V c=(fun j=> -(x j)) := by
    funext j
    have E : (fun i=>c i*V i j)=(fun i=>(0:R)-a i*V i j) := by
      funext i;dsimp [c];grind only
    unfold coordinates
    rw [E,AwgnFieldProjection.finSum_sub,finSum_zero]
    have X := congrFun ha j
    change finSum (fun i=>a i*V i j)=x j at X
    grind only
  refine ⟨c,c0,?_,?_⟩
  · funext j;have H:=congrFun nx j;grind only
  · intro i j h p
    apply nonacute_polar_unused_orthogonal V c c0 off ?_ i j h p
    intro k
    rw [nx,show (fun j=> -(x j))=(fun j=>(-1:R)*x j) by funext j;grind only,dot_scale_right_real]
    have P:=pol k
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
