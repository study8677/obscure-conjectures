import AWGNNegativeConeSupport
import AWGNIndependentDivergentCompactTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 8500000 in
theorem one_divergent_macro_independent_or_negative_guard_span {b d : Nat}
    (D : Fin b→Fin d→R) (DI : CoordinateIndependent D)
    (off : ∀ i j,i≠j→dot (D i) (D j)≤0)
    (x : Fin d→R) (nz : ∃ i,x i≠0) (pol : ∀ i,dot (D i) x≤0) :
    CoordinateIndependent (joinVectors (fun _ : Fin 1=>x) D) ∨
    ∃ c : Fin b→R,(∀ i,0≤c i) ∧ x=(fun j=> -(coordinates D c j)) ∧
      (∃ i,0<c i) ∧ ∀ i j,c i=0→0<c j→dot (D i) (D j)=0 := by
  classical
  let G := joinVectors (fun _ : Fin 1=>x) D
  by_cases GI : CoordinateIndependent G
  · exact Or.inl GI
  · right
    have dep : ∃ c : Fin (1+b)→R,
        (∀ j,finSum (fun i=>c i*G i j)=0) ∧ ∃ i,c i≠0 := by
      by_cases H : ∃ c : Fin (1+b)→R,
          (∀ j,finSum (fun i=>c i*G i j)=0) ∧ ∃ i,c i≠0
      · exact H
      · exfalso
        apply GI
        intro c cz i
        apply Classical.byContradiction
        intro ci
        exact H ⟨c,cz,i,ci⟩
    obtain ⟨c,ce,i,ne⟩ := dep
    let u := c (Fin.castAdd b (0:Fin 1))
    let s := fun j=>c (Fin.natAdd 1 j)
    have rel j : u*x j+coordinates D s j=0 := by
      have E := ce j
      rw [AwgnFieldProjection.finSum_partition (m:=1) (k:=b)] at E
      simp only [G,joinVectors,Fin.addCases_left,Fin.addCases_right,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at E
      change u*x j + finSum (fun i=>s i*D i j)=_ at E
      exact E
    have un : u≠0 := by
      intro H
      have U j : coordinates D s j=0 := by
        have e := rel j; rwa [H,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at e
      have Z := DI s U
      have cz k : c k=0 := Fin.addCases (motive:=fun k=>c k=0)
        (fun k=>by obtain rfl : k=0 := Subsingleton.elim _ _;exact H) Z k
      exact ne (cz i)
    let v := fun i=>s i/u
    have vx : coordinates D v=(fun j=> -(x j)) := by
      funext j
      have t : (fun i=>v i*D i j)=(fun i=>(1/u)*(s i*D i j)) := by
        funext i;dsimp [v];grind only
      unfold coordinates
      rw [t,AwgnFieldProjection.finSum_scale]
      have e := rel j
      change u*x j+finSum (fun i=>s i*D i j)=0 at e
      have d := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) un
      have q := congrArg (fun r:R=>r*(1/u)) e
      grind only
    have np i : 0≤dot (D i) (coordinates D v) := by
      rw [vx,show (fun j=> -(x j))=(fun j=>(-1:R)*x j) by funext j;grind only,dot_scale_right_real]
      have P := pol i
      grind only
    let vv := fun i=> -(v i)
    have xx : coordinates D vv=x := by
      funext j
      have t : (fun i=>vv i*D i j)=(fun i=>(-1:R)*(v i*D i j)) := by funext i;dsimp [vv];grind only
      unfold coordinates
      rw [t,AwgnFieldProjection.finSum_scale]
      have E := congrFun vx j
      change finSum (fun i=>v i*D i j)= -(x j) at E
      rw [E]
      grind only
    have v0 i : 0≤v i := by
      have H := nonacute_polar_coordinates_nonpositive D vv DI off (fun i=>by rw [xx];exact pol i) i
      change -(v i)≤0 at H
      grind only
    have vp : ∃ i,0<v i := by
      apply Classical.byContradiction
      intro H
      have Z : v=(fun _=>0) := funext (fun i=>by have P:=v0 i;have N:=fun h:0<v i=>H ⟨i,h⟩;grind only)
      obtain ⟨j,h⟩ := nz
      have E := congrFun vx j
      rw [Z] at E
      simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at E
      exact h (by grind only)
    exact ⟨v,v0,(funext fun j=>by have H:=congrFun vx j;grind only),vp,
      (fun i j a b=>nonacute_polar_unused_orthogonal D v v0 off np i j a b)⟩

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
