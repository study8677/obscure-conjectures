import AWGNTwoPolarActiveLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates dot finSum)

theorem two_polar_coordinates_singleton {d : Nat} (V : Fin 2→Fin d→R) (c : Fin 2→R)
    (i : Fin 2) (z : c (other_polar_label i)=0) :
    coordinates V c=(fun k=>c i*V i k) := by
  funext k
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  change c 0*V 0 k+c 1*V 1 k=c i*V i k
  revert z
  refine Fin.cases (motive:=fun i=>c (other_polar_label i)=0→c 0*V 0 k+c 1*V 1 k=c i*V i k) ?_ ?_ i
  · intro z
    have z' : c 1=0 := z
    rw [z',AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]
  · intro j z
    obtain rfl : j=0 := Subsingleton.elim _ _
    have z' : c 0=0 := z
    rw [z',AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
    have e : (0 : Fin 1).succ=(1 : Fin 2) := Fin.ext rfl
    rw [e]

theorem two_polar_two_disjoint_directions {d : Nat} (V : Fin 2→Fin d→R) (a b : Fin 2→R)
    (a0 : ∀ i,0≤a i) (aa : ∃ i,0<a i) (bb : ∃ j,0<b j)
    (dis : ∀ i,0<a i→b i=0) :
    ∃ (i : Fin 2) (r : R),0<r ∧ ∃ q:R,0<q ∧
      (∀ k,-coordinates V a k= -(r*V i k)) ∧
      (∀ k,-coordinates V b k= -(q*V (other_polar_label i) k)) := by
  obtain ⟨i,ip,ai,bi,bp⟩ := two_polar_disjoint_nonempty_supports_exact a b a0 aa bb dis
  have other_other : ∀ i : Fin 2,other_polar_label (other_polar_label i)=i := by decide
  have zz : b (other_polar_label (other_polar_label i))=0 := by rwa [other_other]
  exact ⟨i,a i,ip,b (other_polar_label i),bp,
    (fun k=>by rw [two_polar_coordinates_singleton V a i ai]),
    (fun k=>by rw [two_polar_coordinates_singleton V b (other_polar_label i) zz])⟩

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
