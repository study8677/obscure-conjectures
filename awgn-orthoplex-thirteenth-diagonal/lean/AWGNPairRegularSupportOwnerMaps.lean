import AWGNVirtualOwnerRestriction
import AWGNPairRegularActiveSupportPhysical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

def pairSupportIn {r b : Nat} (S : Fin r→Fin b) : Fin (2+r)→Fin (2+b) :=
  Fin.addCases pairRegularA (fun i=>pairRegularB (S i))

theorem pair_support_in_left {r b : Nat} (S : Fin r→Fin b) (i : Fin 2) :
    pairSupportIn S (pairRegularA i)=pairRegularA i := by
  simp only [pairSupportIn,pairRegularA,Fin.addCases_left]

theorem pair_support_in_right {r b : Nat} (S : Fin r→Fin b) (i : Fin r) :
    pairSupportIn S (pairRegularB i)=pairRegularB (S i) := by
  simp only [pairSupportIn,pairRegularB,Fin.addCases_right]

theorem pair_support_in_injective {r b : Nat} (S : Fin r→Fin b) (Si : Function.Injective S) :
    Function.Injective (pairSupportIn S) := by
  intro i j
  refine Fin.addCases (motive:=fun i=>pairSupportIn S i=pairSupportIn S j→i=j) (fun i=>?_) (fun i=>?_) i
  · refine Fin.addCases (motive:=fun j=>pairSupportIn S (pairRegularA i)=pairSupportIn S j→pairRegularA i=j) ?_ ?_ j
    · intro j h
      change pairSupportIn S (pairRegularA i)=pairSupportIn S (pairRegularA j) at h
      rw [pair_support_in_left,pair_support_in_left] at h
      have H := congrArg Fin.val h
      change i.val=j.val at H
      have E : i=j := Fin.ext H
      exact congrArg (fun u : Fin 2=>pairRegularA (b:=r) u) E
    · intro j h
      change pairSupportIn S (pairRegularA i)=pairSupportIn S (pairRegularB j) at h
      rw [pair_support_in_left,pair_support_in_right] at h
      have q:=congrArg Fin.val h
      change i.val=2+(S j).val at q
      have h:=i.isLt
      omega
  · refine Fin.addCases (motive:=fun j=>pairSupportIn S (pairRegularB i)=pairSupportIn S j→pairRegularB i=j) ?_ ?_ j
    · intro j h
      change pairSupportIn S (pairRegularB i)=pairSupportIn S (pairRegularA j) at h
      rw [pair_support_in_left,pair_support_in_right] at h
      have q:=congrArg Fin.val h
      change 2+(S i).val=j.val at q
      have h:=j.isLt
      omega
    · intro j h
      change pairSupportIn S (pairRegularB i)=pairSupportIn S (pairRegularB j) at h
      rw [pair_support_in_right,pair_support_in_right] at h
      have q:=congrArg Fin.val h
      change 2+(S i).val=2+(S j).val at q
      exact congrArg pairRegularB (Si (Fin.ext (by omega)))

theorem pair_support_in_partition {r b e : Nat} (S : Fin r→Fin b) (T : Fin e→Fin b)
    (part : ∀ i,(∃ j,i=S j) ∨ ∃ j,i=T j) :
    ∀ i,(∃ j,i=pairSupportIn S j) ∨ ∃ j,i=pairRegularB (T j) := by
  refine Fin.addCases (motive:=fun i=>(∃ j,i=pairSupportIn S j) ∨ ∃ j,i=pairRegularB (T j)) ?_ ?_
  · intro i
    exact Or.inl ⟨pairRegularA i,(pair_support_in_left S i).symm⟩
  · intro i
    rcases part i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl ⟨pairRegularB j,(pair_support_in_right S j).symm⟩
    · exact Or.inr ⟨j,rfl⟩

theorem pair_support_in_disjoint {r b e : Nat} (S : Fin r→Fin b) (T : Fin e→Fin b)
    (dis : ∀ i j,S i≠T j) (i : Fin (2+r)) (j : Fin e) :
    pairSupportIn S i≠pairRegularB (T j) := by
  refine Fin.addCases (motive:=fun i=>pairSupportIn S i≠pairRegularB (T j)) ?_ ?_ i
  · intro i h
    change pairSupportIn S (pairRegularA i)=pairRegularB (T j) at h
    rw [pair_support_in_left] at h
    have q:=congrArg Fin.val h
    change i.val=2+(T j).val at q
    have h:=i.isLt
    omega
  · intro i h
    change pairSupportIn S (pairRegularB i)=pairRegularB (T j) at h
    rw [pair_support_in_right] at h
    have q:=congrArg Fin.val h
    change 2+(S i).val=2+(T j).val at q
    exact dis i j (Fin.ext (by omega))

set_option maxHeartbeats 4200000 in
theorem pair_regular_support_owner_restriction {m n d r b e : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (A : Fin 2→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (inj : Function.Injective (pairRegularSites A B))
    (S : Fin r→Fin b) (T : Fin e→Fin b) (Si : Function.Injective S)
    (part : ∀ i,(∃ j,i=S j) ∨ ∃ j,i=T j) (dis : ∀ i j,S i≠T j)
    (s eps : Nat→R) (α : Nat→Fin 2→R) (β βhat : Nat→Fin b→R)
    (βZ : ∀ t i,(∀ j,S j≠i)→β t i=0) (βE : ∀ t i,βhat t (S i)=β t (S i)) :
    let src := pairRegularSites A B
    let raw := fun t=>pairRegularSites (α t) (β t)
    let N := fun t=>finSum (raw t)
    let η := fun t i=>raw t i/N t
    let θ := fun t i=>pairRegularSites (α t) (βhat t) i/N t
    let X := fun t=>coordinates (fun j=>Z t (src j)) (η t)
    let A' := fun i=>src (pairSupportIn S i)
    let B' := fun i=>B (T i)
    let oa := fun i=>virtualOwnerTag A' (o i)
    let ob := fun i=>virtualOwnerTag B' (o i)
    let η' := fun t i=>η t (pairSupportIn S i)
    let U := fun t=>coordinates (fun j=>Z t (A' j)) (η' t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ t i,realAbs (projectionCoefficients (W t) (hw t) (X t) i)≤
      eps t*mixedOwnerRadius (fun i=>virtualOwnerTag src (o i)) s θ t i) →
    (∀ t,X t=U t) ∧
    (∀ t,finSum (η' t)=finSum (η t)) ∧
    (∀ t i j,ob i=none→oa i=some j→realAbs (x t i)≤eps t*(η' t j/s t)) ∧
    (∀ t i,ob i=none→oa i=none→realAbs (x t i)≤eps t) := by
  intro src raw N η θ X A' B' oa ob η' U x coeff
  have maskZ t i (exclusive : ∀ j,pairSupportIn S j≠i) : η t i=0 := by
    revert exclusive
    refine Fin.addCases (motive:=fun i=>(∀ j,pairSupportIn S j≠i)→η t i=0) ?_ ?_ i
    · intro i ne
      exact False.elim (ne (pairRegularA i) (pair_support_in_left S i))
    · intro i ne
      have nz j : S j≠i := by
        intro h
        exact ne (pairRegularB j) ((pair_support_in_right S j).trans (congrArg pairRegularB h))
      change pairRegularSites (α t) (β t) (pairRegularB i)/N t=0
      rw [pairRegular_B,βZ t i nz]
      grind only
  have maskE t i : θ t (pairSupportIn S i)=η' t i := by
    refine Fin.addCases (motive:=fun i=>θ t (pairSupportIn S i)=η' t i) ?_ ?_ i
    · intro i
      change θ t (pairSupportIn S (pairRegularA i))=η t (pairSupportIn S (pairRegularA i))
      simp only [η,raw,θ,pair_support_in_left,pairRegular_A]
    · intro i
      change θ t (pairSupportIn S (pairRegularB i))=η t (pairSupportIn S (pairRegularB i))
      simp only [η,raw,θ,pair_support_in_right,pairRegular_B,βE]
  have HH := virtual_coefficients_restrict_active_labels W hw Z o src inj
    (pairSupportIn S) (fun i=>pairRegularB (T i)) (pair_support_in_injective S Si)
    (pair_support_in_partition S T part) (pair_support_in_disjoint S T dis) s eps η θ maskZ maskE coeff
  have eq : (fun i=>src (pairRegularB (T i)))=B' := by funext i;exact pairRegular_B A B (T i)
  simp only [eq] at HH
  refine ⟨fun t=>(HH.1 t).symm,?_,HH.2.1,HH.2.2⟩
  intro t
  have E : η t=extendRegularWeight (pairSupportIn S) (η' t) := by
    funext i
    by_cases H : ∃ j,i=pairSupportIn S j
    · obtain ⟨j,rfl⟩ := H
      exact (extend_regular_weight_at_active _ (pair_support_in_injective S Si) (η' t) j).symm
    · have M : ∀ j,pairSupportIn S j≠i := fun j e=>H ⟨j,e.symm⟩
      rw [maskZ t i M,extend_regular_weight_at_inactive _ _ _ M]
  have L := extend_regular_weight_coordinates (d:=1) (pairSupportIn S) (η' t) (fun _ _=>1)
  rw [←E] at L
  have J := congrFun L 0
  simpa only [coordinates,Lean.Grind.Semiring.mul_one] using J.symm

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
