import AWGNBoundedFamilyFullPolarCone

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

theorem orthogonal_polar_vectors_disjoint_supports {d k : Nat}
    (V : Fin k→Fin d→R) (VI : CoordinateIndependent V)
    (c b : Fin k→R) (c0 : ∀ a,0≤c a)
    (cross : ∀ a j,c a=0→0<c j→dot (V a) (V j)=0)
    (van : ∀ a,0<c a→dot (V a) (coordinates V b)=0) :
    ∀ a,0<c a→b a=0 := by
  classical
  let s := fun i=>if 0<c i then b i else 0
  let y := coordinates V s
  have y0 a (ap : 0<c a) : dot (V a) y=0 := by
    have H := van a ap
    rw [AwgnFieldProjection.dot_coordinates] at H
    change dot (V a) (coordinates V s)=0
    rw [AwgnFieldProjection.dot_coordinates]
    have eq : (fun i=>s i*dot (V a) (V i))=(fun i=>b i*dot (V a) (V i)) := by
      funext i
      by_cases hp : 0<c i
      · simp only [s,hp,ite_true]
      · have z : c i=0 := by have H:=c0 i;grind only
        rw [dot_comm (V a),cross i a z ap,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.mul_zero]
    rwa [eq]
  have yy : dot y y=0 := by
    change dot y (coordinates V s)=0
    rw [AwgnFieldProjection.dot_coordinates]
    have eq : (fun i=>s i*dot y (V i))=(fun _=>0) := by
      funext i
      by_cases hi : 0<c i
      · rw [dot_comm y,y0 i hi,AwgnFieldToolkit.mul_zero]
      · simp only [s,hi,ite_false,AwgnFieldToolkit.zero_mul]
    rw [eq,AwgnFieldProjection.finSum_zero]
  have s0 := VI s (AwgnFieldProjection.dot_self_eq_zero y yy)
  intro a ap
  simpa only [s,ap,ite_true] using s0 a

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for q in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains q do
          throwError m!"unexpected axiom {q} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
