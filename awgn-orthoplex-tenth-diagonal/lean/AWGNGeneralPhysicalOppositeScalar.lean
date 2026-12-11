import AWGNGeneralOppositeScalar
import AWGNPhysicalThreeResidualEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_comm dot_coordinates finSum)

def generalOppositeAnchor {k : Nat} (i : Fin 2) : Fin (2+k) := Fin.castAdd k i
def generalOppositeResidual {k : Nat} (i : Fin k) : Fin (2+k) := Fin.natAdd 2 i
def generalOppositeRetraction {k : Nat} (i : Fin (2+k)) : Fin (k+1) :=
  Fin.addCases (motive:=fun _=>Fin (k+1)) (fun _ : Fin 2=>0) (fun i : Fin k=>i.succ) i

theorem general_physical_opposite_bounded_scalar_lower {d k : Nat} (hk : 1≤k)
    (x y : Nat→Fin (2+k)→Fin d→R) (T : Nat→R) (α : Nat→Fin 2→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (z D : R) (hD : 0≤D) (v : Fin k→R)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (generalOppositeAnchor i)) (α t)
    (∀ i,RealConverges (fun t=>dot (A t) (X t (generalOppositeResidual i))) (D*(z*v i)))→
    (∀ i j,RealConverges (fun t=>dot (X t (generalOppositeResidual i)) (X t (generalOppositeResidual j))) (D*(v i*v j)))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A mix res
  classical
  have pick (t : Nat) (r : Fin k) : ∃ i : Fin 2,dot (A t) (X t (generalOppositeResidual r))≤
      dot (X t (generalOppositeAnchor i)) (X t (generalOppositeResidual r)) := by
    obtain ⟨i,H⟩ := weighted_finite_average_has_a_maximum (α t)
      (fun i=>dot (X t (generalOppositeAnchor i)) (X t (generalOppositeResidual r))) (by decide) (hα t) (hm t)
    refine ⟨i,?_⟩
    change dot (coordinates (fun i=>X t (generalOppositeAnchor i)) (α t)) (X t (generalOppositeResidual r))≤_
    rw [dot_comm,dot_coordinates]
    have eq : (fun i=>α t i*dot (X t (generalOppositeResidual r)) (X t (generalOppositeAnchor i)))=
        (fun i=>α t i*dot (X t (generalOppositeAnchor i)) (X t (generalOppositeResidual r))) := by
      funext i
      rw [dot_comm (X t (generalOppositeResidual r))]
    rwa [eq]
  let a := fun t r=>generalOppositeAnchor (k:=k) (Classical.choose (pick t r))
  let u : Fin (k+1)→R := Fin.cases z v
  let g (t : Nat) (i j : Fin (k+1)) : R := Fin.cases
    (Fin.cases 0 (fun j=>dot (A t) (X t (generalOppositeResidual j))) j)
    (fun i=>Fin.cases (dot (A t) (X t (generalOppositeResidual i)))
      (fun j=>dot (X t (generalOppositeResidual i)) (X t (generalOppositeResidual j))) j) i
  let f (t : Nat) (i j : Fin (k+1)) : Fin (2+k)×Fin (2+k) := Fin.cases
    (Fin.cases (generalOppositeAnchor 0,generalOppositeAnchor 0) (fun j=>(a t j,generalOppositeResidual j)) j)
    (fun i=>Fin.cases (generalOppositeResidual i,a t i) (fun j=>(generalOppositeResidual i,generalOppositeResidual j)) j) i
  have conv (i j : Fin (k+1)) (ne : i≠j) :
      RealConverges (fun t=>g t i j) (D*(u i*u j)) := by
    refine Fin.cases (fun ne=>?_ ) (fun r ne=>?_) i ne
    · refine Fin.cases (fun hh=>False.elim (hh rfl)) (fun j _=>?_) j ne
      simpa [g,u] using mix j
    · refine Fin.cases (fun _=>?_) (fun s _=>?_) j ne
      · have E : v r*z=z*v r := by grind
        simpa [g,u,E] using mix r
      · simpa [g,u] using res r s
  have ret (t : Nat) (i j : Fin (k+1)) :
      generalOppositeRetraction (f t i j).1=i ∧ generalOppositeRetraction (f t i j).2=j := by
    refine Fin.cases ?_ (fun r=>?_) i <;>
      refine Fin.cases ?_ (fun s=>?_) j <;>
      simp [f,a,generalOppositeRetraction,generalOppositeAnchor,generalOppositeResidual]
  have E t i j := scale_center_dot (x t) (y t) (T t) i j
  have lower (t : Nat) (i j : Fin (k+1)) (ne : i≠j) : g t i j≤dot (X t (f t i j).1) (X t (f t i j).2) := by
    refine Fin.cases (fun ne=>?_) (fun r ne=>?_) i ne
    · refine Fin.cases (fun hh=>False.elim (hh rfl)) (fun j _=>?_) j ne
      simpa [g,f,a] using Classical.choose_spec (pick t j)
    · refine Fin.cases (fun _=>?_) (fun s _=>?_) j ne
      · simpa [g,f,a,dot_comm] using Classical.choose_spec (pick t r)
      · exact AwgnFieldToolkit.le_refl
  exact general_opposite_scalar_bounded_energy hk u D hD (fun t e=>g t e.1 e.2)
    x y (fun t=>T t*T t) φ hφ0 hφ1 (fun t e=>f t e.1 e.2) generalOppositeRetraction
    (fun t e=>ret t e.1 e.2) (fun e=>conv e.1 e.2)
    (fun t e ne=>by simpa only [←E] using lower t e.1 e.2 ne)


theorem general_physical_opposite_divergent_scalar_lower {d k : Nat}
    (x y : Nat→Fin (2+k)→Fin d→R) (T : Nat→R)
    (ζ : Nat→R) (z : Nat→Fin k→R) (v : Fin k→R) (K D : R) (hD : 0≤D)
    (conv : ∀ i,RealConverges (fun t=>z t i) (v i))
    (cap : ∀ t i,ζ t*z t i≤K)
    (divg : (DivergesPositively ζ ∧ ∀ t,0<ζ t) ∨
             (DivergesPositively (fun t=> -ζ t) ∧ ∀ t,0< -ζ t))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    (∀ i j,RealConverges (fun t=>dot (X t (generalOppositeResidual i)) (X t (generalOppositeResidual j))) (D*(v i*v j)))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X h
  have pos := opposite_scalar_divergent_products ζ z v K conv cap divg
  let I := List.finRange k
  let L := withinList I
  let f := fun i : Fin k=>generalOppositeResidual i
  let M := L.map (fun e : Fin k×Fin k=>(f e.1,f e.2))
  have inj (i j : Fin k) (E : f i=f j) : i=j := by
    have H := congrArg Fin.val E
    apply Fin.ext
    dsimp [f,generalOppositeResidual] at H
    omega
  have hM : NoMixedOrientation M :=
    no_mixed_orientation_lift L f inj (within_oriented_unique I (List.nodup_finRange k))
  have hneM e (he : e∈M) : e.1≠e.2 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact fun E=>(within_pair_mem I r hr).2.2 (List.nodup_finRange k) (inj _ _ E)
  have cnt : 2*M.length+k=k*k := by
    have E := within_list_count I
    simpa [M,L,I] using E
  have CR := congrArg (fun a : Nat=>(a:R)) cnt
  rw [natr_add,natr_mul,natr_mul] at CR
  have B : 4*((k:R)*(k:R)-(k:R))≤8*(M.length:R) := by grind
  let g := fun e : Fin k×Fin k=>D*(v e.1*v e.2)
  have S : 0≤(L.map g).foldr (·+·) 0 :=
    PlanarAux.planar_fold_nonneg L _ (fun e _=>AwgnFieldToolkit.mul_nonneg hD (pos e.1 e.2))
  let E := fun t (e : Fin k×Fin k)=>dot (X t (f e.1)) (X t (f e.2))
  have LL := limit_fixed_list_fold L E g (fun e _=>h e.1 e.2)
  intro ε hε
  obtain ⟨N,HN⟩ := LL (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  have Z := (HN t ht).2
  have G := selected_centroid_edge_list_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1 M hM hneM
  have Q : (L.map (E t)).foldr (·+·) 0 =
      (M.map (fun e=>(T t*T t)*dot (pairCenter (x t e.1) (y t e.1))
        (pairCenter (x t e.2) (y t e.2)))).foldr (·+·) 0 := by
    simp only [M,List.map_map]
    have Eq : E t=(fun e : Fin k×Fin k=>(T t*T t)*dot (pairCenter (x t (f e.1)) (y t (f e.1)))
        (pairCenter (x t (f e.2)) (y t (f e.2)))) := by
      funext e
      exact scale_center_dot (x t) (y t) (T t) (f e.1) (f e.2)
    rw [Eq]
    rfl
  change 8*(M.length:R)+8*_≤_ at G
  rw [←Q] at G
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
