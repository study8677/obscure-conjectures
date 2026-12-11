import AWGNOppositeWeightedEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum IndexedRank OriginData orthogBlocks)

theorem weighted_opposite_bounded_scalar {m d k : Nat} (hk : 1≤k)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (α : Nat→Fin 2→R) (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (a D : R) (D0 : 0≤D) (v : Fin k→R)
    (mx : ∀ j,RealConverges (fun t=>dot
      (coordinates (fun i=>centroidCodeScaled X T t (A i)) (α t))
      (centroidCodeScaled X T t (F j))) (D*(a*v j)))
    (rs : ∀ i j,RealConverges (fun t=>dot (centroidCodeScaled X T t (F i))
      (centroidCodeScaled X T t (F j))) (D*(v i*v j)))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  let z := centroidCodeScaled X T
  let U := fun t=>coordinates (fun i=>z t (A i)) (α t)
  have pick (t : Nat) (j : Fin k) : ∃ i : Fin 2,dot (U t) (z t (F j))≤dot (z t (A i)) (z t (F j)) := by
    obtain ⟨i,H⟩ := weighted_finite_average_has_a_maximum (α t)
      (fun i=>dot (z t (A i)) (z t (F j))) (by decide) (α0 t) (α1 t)
    refine ⟨i,?_⟩
    unfold U
    rw [dot_comm,dot_coordinates]
    simpa only [dot_comm (z t (F j))] using H
  let p := fun t j=>A (Classical.choose (pick t j))
  let u : Fin (k+1)→R := Fin.cases a v
  let score (t : Nat) (i j : Fin (k+1)) : R := Fin.cases
    (Fin.cases 0 (fun j=>dot (U t) (z t (F j))) j)
    (fun i=>Fin.cases (dot (U t) (z t (F i))) (fun j=>dot (z t (F i)) (z t (F j))) j) i
  let f (t : Nat) (i j : Fin (k+1)) : CentroidBlock m×CentroidBlock m := Fin.cases
    (Fin.cases (A 0,A 0) (fun j=>(p t j,F j)) j)
    (fun i=>Fin.cases (F i,p t i) (fun j=>(F i,F j)) j) i
  have cv (i j : Fin (k+1)) (ne : i≠j) :
      RealConverges (fun t=>score t i j) (D*(u i*u j)) := by
    refine Fin.cases (fun ne=>?_ ) (fun r ne=>?_) i ne
    · refine Fin.cases (fun hh=>False.elim (hh rfl)) (fun j _=>?_) j ne
      simpa [score,u,U,z] using mx j
    · refine Fin.cases (fun _=>?_) (fun s _=>?_) j ne
      · have E : v r*a=a*v r := by grind
        simpa [score,u,U,z,E] using mx r
      · simpa [score,u,z] using rs r s
  have Ret t (i j : Fin (k+1)) : r (f t i j).1=i ∧ r (f t i j).2=j := by
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;> simp [f,p,ra,rf]
  have Mem t (i j : Fin (k+1)) : (f t i j).1∈centroidBlocks C ∧ (f t i j).2∈centroidBlocks C := by
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;> simp [f,p,am,fm]
  have Low t (i j : Fin (k+1)) (ne : i≠j) : score t i j≤dot (z t (f t i j).1) (z t (f t i j).2) := by
    refine Fin.cases (fun ne=>?_) (fun i ne=>?_) i ne
    · refine Fin.cases (fun hh=>False.elim (hh rfl)) (fun j _=>?_) j ne
      simpa [score,f,p] using Classical.choose_spec (pick t j)
    · refine Fin.cases (fun _=>?_) (fun j _=>?_) j ne
      · simpa [score,f,p,dot_comm] using Classical.choose_spec (pick t i)
      · exact AwgnFieldToolkit.le_refl
  obtain ⟨P,hp,dup,ne,mass⟩ := general_scalar_selection u hk
  have count := congrArg (fun n : Nat=>(n:R)) hp
  rw [natr_add,natr_mul,natr_mul] at count
  have sm : 0≤(P.map (fun e=>D*(u e.1*u e.2))).foldr (·+·) 0 := by
    rw [PlanarAux.planar_fold_scale]
    exact AwgnFieldToolkit.mul_nonneg D0 mass
  exact weighted_edge_retraction_energy C hfull reg ho X hX T P (fun t e=>f t e.1 e.2) r dup ne
    (fun t e=>Ret t e.1 e.2) (fun t e _=>Mem t e.1 e.2) (by grind only)
    (fun t e=>score t e.1 e.2) (fun e=>D*(u e.1*u e.2)) (fun e em=>cv e.1 e.2 (ne e em))
    sm (fun t e em=>Low t e.1 e.2 (ne e em)) φ φ0 φ1

theorem weighted_opposite_divergent_scalar {m d k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (F : Fin k→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (r : CentroidBlock m→Fin k)
    (rf : ∀ i,r (F i)=i)
    (ζ : Nat→R) (z : Nat→Fin k→R) (v : Fin k→R) (K D : R) (D0 : 0≤D)
    (conv : ∀ i,RealConverges (fun t=>z t i) (v i)) (cap : ∀ t i,ζ t*z t i≤K)
    (divg : (DivergesPositively ζ ∧ ∀ t,0<ζ t) ∨
             (DivergesPositively (fun t=> -ζ t) ∧ ∀ t,0< -ζ t))
    (rs : ∀ i j,RealConverges (fun t=>dot (centroidCodeScaled X T t (F i))
      (centroidCodeScaled X T t (F j))) (D*(v i*v j)))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  have sign := opposite_scalar_divergent_products ζ z v K conv cap divg
  let I := List.finRange k
  let P := withinList I
  have dup := within_oriented_unique I (List.nodup_finRange k)
  have ne : ∀ e∈P,e.1≠e.2 := fun e em=>(within_pair_mem I e em).2.2 (List.nodup_finRange k)
  have len : 2*P.length+k=k*k := by simpa [P,I] using within_list_count I
  have Cn := congrArg (fun n : Nat=>(n:R)) len
  rw [natr_add,natr_mul,natr_mul] at Cn
  exact weighted_edge_retraction_energy C hfull reg ho X hX T P (fun _ e=>(F e.1,F e.2)) r dup ne
    (fun _ e=>⟨rf e.1,rf e.2⟩) (fun _ e _=>⟨fm e.1,fm e.2⟩) (by grind only)
    (fun t e=>dot (centroidCodeScaled X T t (F e.1)) (centroidCodeScaled X T t (F e.2)))
    (fun e=>D*(v e.1*v e.2)) (fun e _=>rs e.1 e.2)
    (PlanarAux.planar_fold_nonneg P _ (fun e _=>AwgnFieldToolkit.mul_nonneg D0 (sign e.1 e.2)))
    (fun _ _ _=>AwgnFieldToolkit.le_refl) φ φ0 φ1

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
