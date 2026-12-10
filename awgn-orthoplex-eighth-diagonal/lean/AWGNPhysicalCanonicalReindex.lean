import AWGNFourRayWithoutInvertibility
import AWGNProjectionReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec finSum)

def appendIndexPermutation {m g : Nat} (p : Fin m→Fin m) (i : Fin (m+g)) : Fin (m+g) :=
  Fin.addCases (motive:=fun _=>Fin (m+g)) (fun j=>Fin.castAdd g (p j)) (Fin.natAdd m) i

def doubleIndexPermutation {m : Nat} (p : Fin m→Fin m) (i : Fin (m+m)) : Fin (m+m) :=
  Fin.addCases (motive:=fun _=>Fin (m+m)) (fun j=>Fin.castAdd m (p j)) (fun j=>Fin.natAdd m (p j)) i

theorem append_index_perm_inv {m g : Nat} (p q : Fin m→Fin m) (hp : ∀ i,q (p i)=i)
    (i : Fin (m+g)) : appendIndexPermutation q (appendIndexPermutation p i)=i := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [appendIndexPermutation,hp]

theorem double_index_perm_inv {m : Nat} (p q : Fin m→Fin m) (hp : ∀ i,q (p i)=i)
    (i : Fin (m+m)) : doubleIndexPermutation q (doubleIndexPermutation p i)=i := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [doubleIndexPermutation,hp]
  · unfold doubleIndexPermutation
    rw [Fin.addCases_right,Fin.addCases_right,hp]

theorem dot_reindexed_coords {d : Nat} (u v : Fin d→R) (p q : Fin d→Fin d)
    (hp : ∀ j,q (p j)=j) (hq : ∀ j,p (q j)=j) :
    dot (fun j=>u (p j)) (fun j=>v (p j))=dot u v :=
  fin_sum_reindex p q hp hq (fun j=>u j*v j)

theorem ordered_energy_reindex {m d : Nat} (x : Fin m→Fin d→R) (φ : R→R) (s : R)
    (p q : Fin m→Fin m) (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i)
    (u v : Fin d→Fin d) (hu : ∀ i,v (u i)=i) (hv : ∀ i,u (v i)=i) :
    orderedTangentEnergy φ s (fun i j=>x (p i) (u j))=orderedTangentEnergy φ s x := by
  classical
  let f := fun i j=>if i=j then (0:R) else φ (s*dot (x i) (x j))
  have S (i j : Fin m) : (if i=j then (0:R) else
        φ (s*dot (fun k=>x (p i) (u k)) (fun k=>x (p j) (u k))))=f (p i) (p j) := by
    rw [dot_reindexed_coords _ _ u v hu hv]
    have H : p i=p j ↔ i=j := by
      constructor
      · intro E;exact (hp i).symm.trans ((congrArg q E).trans (hp j))
      · intro E;rw [E]
    simp only [f,H]
  let row := fun i=>finSum (f i)
  have er : orderedTangentEnergy φ s (fun i j=>x (p i) (u j))=finSum (fun i=>row (p i)) := by
    unfold orderedTangentEnergy
    congr
    funext i
    simp only [S,row]
    exact fin_sum_reindex p q hp hq (f (p i))
  rw [er,fin_sum_reindex p q hp hq]
  rfl

theorem paired_energy_reindex {m g : Nat} (x y : Fin m→Fin (m+g)→R) (φ : R→R) (s : R)
    (p q : Fin m→Fin m) (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i) :
    orderedTangentEnergy φ s (pairedSites
       (fun i j=>x (p i) (appendIndexPermutation p j))
       (fun i j=>y (p i) (appendIndexPermutation p j)))=
    orderedTangentEnergy φ s (pairedSites x y) := by
  have id : pairedSites (fun i j=>x (p i) (appendIndexPermutation p j))
       (fun i j=>y (p i) (appendIndexPermutation p j))=
       (fun i j=>(pairedSites x y) (doubleIndexPermutation p i) (appendIndexPermutation p j)) := by
    funext i j
    refine Fin.addCases (fun _=>?_) (fun _=>?_) i
    · simp [pairedSites,doubleIndexPermutation]
    · unfold pairedSites doubleIndexPermutation
      rw [Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]
  rw [id]
  exact ordered_energy_reindex _ _ _ _ _ (double_index_perm_inv _ _ hp) (double_index_perm_inv _ _ hq)
    _ _ (append_index_perm_inv _ _ hp) (append_index_perm_inv _ _ hq)

theorem canonical_axis_under_reindex {m g : Nat} (p q : Fin m→Fin m)
    (hp : ∀ i,q (p i)=i) (i : Fin m) (j : Fin (m+g)) :
    (basisVec (Fin.castAdd g (p i)) : Fin (m+g)→R) (appendIndexPermutation p j)=basisVec (Fin.castAdd g i) j := by
  have H : appendIndexPermutation p j=Fin.castAdd g (p i) ↔ j=Fin.castAdd g i := by
    constructor
    · intro E
      have G := congrArg (appendIndexPermutation (g:=g) q) E
      rw [append_index_perm_inv _ _ hp] at G
      simpa [appendIndexPermutation,hp] using G
    · intro E
      rw [E]
      simp [appendIndexPermutation]
  simp only [basisVec,H]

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
