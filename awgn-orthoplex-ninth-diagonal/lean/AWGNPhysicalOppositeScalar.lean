import AWGNOppositeScalarSelection
import AWGNPhysicalThreeResidualEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_comm dot_coordinates finSum)

def oppositeAnchor (i : Fin 2) : Fin 5 := Fin.castAdd 3 i
def oppositeResidual (i : Fin 3) : Fin 5 := Fin.natAdd 2 i
def oppositeRetraction (i : Fin 5) : Fin 4 :=
  Fin.addCases (motive:=fun _=>Fin 4) (fun _ : Fin 2=>0) (fun i : Fin 3=>i.succ) i

theorem physical_opposite_bounded_scalar_lower {d : Nat}
    (x y : Nat→Fin 5→Fin d→R) (T : Nat→R) (α : Nat→Fin 2→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (z D : R) (hD : 0≤D) (v : Fin 3→R)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (oppositeAnchor i)) (α t)
    (∀ i,RealConverges (fun t=>dot (A t) (X t (oppositeResidual i))) (D*(z*v i)))→
    (∀ i j,RealConverges (fun t=>dot (X t (oppositeResidual i)) (X t (oppositeResidual j))) (D*(v i*v j)))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A mix res
  classical
  have pick (t : Nat) (r : Fin 3) : ∃ i : Fin 2,dot (A t) (X t (oppositeResidual r))≤
      dot (X t (oppositeAnchor i)) (X t (oppositeResidual r)) := by
    obtain ⟨i,H⟩ := weighted_finite_average_has_a_maximum (α t)
      (fun i=>dot (X t (oppositeAnchor i)) (X t (oppositeResidual r))) (by decide) (hα t) (hm t)
    refine ⟨i,?_⟩
    change dot (coordinates (fun i=>X t (oppositeAnchor i)) (α t)) (X t (oppositeResidual r))≤_
    rw [dot_comm,dot_coordinates]
    have eq : (fun i=>α t i*dot (X t (oppositeResidual r)) (X t (oppositeAnchor i)))=
        (fun i=>α t i*dot (X t (oppositeAnchor i)) (X t (oppositeResidual r))) := by
      funext i
      rw [dot_comm (X t (oppositeResidual r))]
    rwa [eq]
  let a := fun t r=>oppositeAnchor (Classical.choose (pick t r))
  let u : Fin 4→R := Fin.cases z v
  let g (t : Nat) (i j : Fin 4) : R := Fin.cases
    (Fin.cases 0 (fun j=>dot (A t) (X t (oppositeResidual j))) j)
    (fun i=>Fin.cases (dot (A t) (X t (oppositeResidual i)))
      (fun j=>dot (X t (oppositeResidual i)) (X t (oppositeResidual j))) j) i
  let f (t : Nat) (i j : Fin 4) : Fin 5×Fin 5 := Fin.cases
    (Fin.cases (oppositeAnchor 0,oppositeAnchor 0) (fun j=>(a t j,oppositeResidual j)) j)
    (fun i=>Fin.cases (oppositeResidual i,a t i) (fun j=>(oppositeResidual i,oppositeResidual j)) j) i
  have conv (i j : Fin 4) (ne : i≠j) :
      RealConverges (fun t=>g t i j) (D*(u i*u j)) := by
    refine Fin.cases (fun ne=>?_ ) (fun r ne=>?_) i ne
    · refine Fin.cases (fun hh=>False.elim (hh rfl)) (fun j _=>?_) j ne
      simpa [g,u] using mix j
    · refine Fin.cases (fun _=>?_) (fun s _=>?_) j ne
      · have E : v r*z=z*v r := by grind
        simpa [g,u,E] using mix r
      · simpa [g,u] using res r s
  have ret (t : Nat) (i j : Fin 4) :
      oppositeRetraction (f t i j).1=i ∧ oppositeRetraction (f t i j).2=j := by
    refine Fin.cases ?_ (fun r=>?_) i <;>
      refine Fin.cases ?_ (fun s=>?_) j <;>
      simp [f,a,oppositeRetraction,oppositeAnchor,oppositeResidual]
    decide
  have E t i j := scale_center_dot (x t) (y t) (T t) i j
  have lower (t : Nat) (i j : Fin 4) (ne : i≠j) : g t i j≤dot (X t (f t i j).1) (X t (f t i j).2) := by
    refine Fin.cases (fun ne=>?_) (fun r ne=>?_) i ne
    · refine Fin.cases (fun hh=>False.elim (hh rfl)) (fun j _=>?_) j ne
      simpa [g,f,a] using Classical.choose_spec (pick t j)
    · refine Fin.cases (fun _=>?_) (fun s _=>?_) j ne
      · simpa [g,f,a,dot_comm] using Classical.choose_spec (pick t r)
      · exact AwgnFieldToolkit.le_refl
  exact opposite_scalar_bounded_energy u D hD (fun t e=>g t e.1 e.2)
    x y (fun t=>T t*T t) φ hφ0 hφ1 (fun t e=>f t e.1 e.2) oppositeRetraction
    (fun t e=>ret t e.1 e.2) (fun e=>conv e.1 e.2)
    (fun t e ne=>by simpa only [←E] using lower t e.1 e.2 ne)

theorem physical_opposite_divergent_scalar_lower {d : Nat}
    (x y : Nat→Fin 5→Fin d→R) (T : Nat→R)
    (ζ : Nat→R) (z : Nat→Fin 3→R) (v : Fin 3→R) (K D : R) (hD : 0≤D)
    (conv : ∀ i,RealConverges (fun t=>z t i) (v i))
    (cap : ∀ t i,ζ t*z t i≤K)
    (divg : (DivergesPositively ζ ∧ ∀ t,0<ζ t) ∨
             (DivergesPositively (fun t=> -ζ t) ∧ ∀ t,0< -ζ t))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    (∀ i j,RealConverges (fun t=>dot (X t (oppositeResidual i)) (X t (oppositeResidual j))) (D*(v i*v j)))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X h ε hε
  have pos := opposite_scalar_divergent_products ζ z v K conv cap divg
  have L := limit_add _ _ _ _ (limit_add _ _ _ _ (h 0 1) (h 0 2)) (h 1 2)
  obtain ⟨N,H⟩ := L (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  let e : PlanarAux.Edge := ⟨(2,3),by decide⟩
  let f : PlanarAux.Edge := ⟨(2,4),by decide⟩
  let g : PlanarAux.Edge := ⟨(3,4),by decide⟩
  have G := three_centroid_edges_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1
    (show e≠f by decide) (show e≠g by decide) (show f≠g by decide)
  dsimp [e,f,g] at G
  have J := (H t ht).2
  change D*(v 0*v 1)+D*(v 0*v 2)+D*(v 1*v 2)-(dot (X t 2) (X t 3)+dot (X t 2) (X t 4)+dot (X t 3) (X t 4))<ε/8 at J
  rw [scale_center_dot,scale_center_dot,scale_center_dot] at J
  have P := AwgnFieldToolkit.mul_nonneg hD (pos 0 1)
  have Q := AwgnFieldToolkit.mul_nonneg hD (pos 0 2)
  have W := AwgnFieldToolkit.mul_nonneg hD (pos 1 2)
  grind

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
