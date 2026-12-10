import AWGNBoundedFirstPairEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates dot finSum OriginData IndexedRank orthogBlocks)

/-- One convex macro and k singleton receivers with nonnegative limit scores. -/
theorem bounded_macro_all_scores_energy {m d k a : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (a+1)→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (α : Nat→Fin (a+1)→R) (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let M : Nat→Fin (k+1)→Fin d→R := fun t=>Fin.cases (U t) (fun i=>Z t (F i))
    (∃ l : Fin (k+1)→Fin (k+1)→R, (∀ i j,0≤l i j) ∧
      (∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (l i j))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z U M hh
  obtain ⟨l,l0,lim⟩ := hh
  let src : Fin (k+1)→Fin (a+1)→CentroidBlock m := Fin.cases A (fun i _=>F i)
  have ret i j : r (src i j)=i := Fin.cases (ra j) (fun i=>rf i) i
  have mem i j : src i j∈centroidBlocks C := Fin.cases (am j) (fun i=>fm i) i
  let w : Nat→Fin (k+1)→Fin (a+1)→R := fun t=>Fin.cases (α t) (fun _=>Fin.cases 1 (fun _=>0))
  have w0 t i j : 0≤w t i j := by
    refine Fin.cases (α0 t j) (fun _=>?_) i
    change (0:R)≤Fin.cases (1:R) (fun _ : Fin a=>0) j
    exact Fin.cases (show (0:R)≤1 by grind only) (fun _=>AwgnFieldToolkit.le_refl) j
  have w1 t i : finSum (w t i)=1 := by
    refine Fin.cases (α1 t) (fun _=>?_) i
    change finSum (Fin.cases (1:R) (fun _ : Fin a=>0))=1
    rw [AwgnFieldProjection.finSum_succ]
    change (1:R)+finSum (fun _ : Fin a=>(0:R))=1
    rw [AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
  have eq t i : coordinates (fun j=>Z t (src i j)) (w t i)=M t i := by
    refine Fin.cases rfl (fun i=>?_) i
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ]
    change (1:R)*Z t (F i) j+finSum (fun _ : Fin a=>(0:R)*Z t (F i) j)=Z t (F i) j
    rw [Lean.Grind.Semiring.one_mul]
    simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
  apply weighted_macro_pairs_lower (by omega : 0<a+1) C full reg ho X hX T src r ret mem w w0 w1
    l (fun i j _=>l0 i j) φ φ0 φ1
  intro i j ij
  change RealConverges (fun t=>dot (coordinates (fun a=>Z t (src i a)) (w t i))
    (coordinates (fun a=>Z t (src j a)) (w t j))) (l i j)
  simpa only [eq] using lim i j ij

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
