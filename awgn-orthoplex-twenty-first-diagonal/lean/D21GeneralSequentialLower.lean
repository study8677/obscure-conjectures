import D21AllSingularSourceLower
import D21RegularDeletion
import AWGNPhysicalOppositeTransfer
import AWGNLimitCode

namespace AwgnD21.GeneralSequentialLower
open AwgnCompletion
open AwgnFieldProjection
open AwgnD21.AllSingularSourceLower
open AwgnD21.RegularDeletion
open AwgnD21.HarmonicTail

local notation "R" => RatCompletion

/-- Sequential tangent lower bound for arbitrary excess k≥1. Regular
limiting blocks are deleted by induction in the actual ambient
dimension; every all-singular case is handled by the physical normal
stage and the terminal energy lift. No D21 shape premise. -/
theorem sequential_tangent_lower (n k : Nat) (hk : 1≤k) :
    ∀ (X : Nat → Fin (n+k) → Fin n → R) (T : Nat → R) (K : R),
      DivergesPositively T → (∀ t,0<T t) → 0≤K →
      (∀ t i,dot (X t i) (X t i)=1) →
      (∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K) →
      ∀ φ : R→R,(∀ a,0≤φ a)→(∀ a,1+a≤φ a)→
      ∀ ε : R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X T K esc pos K0 unit cap φ φ0 φ1
    cases n with
    | zero =>
      have h := unit 0 (⟨0,by omega⟩ : Fin (0+k))
      change finSum (fun i : Fin 0=>X 0 ⟨0,by omega⟩ i*X 0 ⟨0,by omega⟩ i)=1 at h
      rw [finSum_zero_size] at h
      exfalso
      have h1 : (0:R)<1 := by grind
      grind only
    | succ e =>
      apply eventual_lower_via_subsequence
      intro ζ hz
      obtain ⟨σ,hσ,V,lim⟩ := AwgnSphere.unit_sphere_code_subsequence (fun t=>X (ζ t)) (fun t=>unit (ζ t))
      let s := fun t=>ζ (σ t)
      let Z := fun t=>X (s t)
      let U := fun t=>T (s t)
      have us : DivergesPositively U :=
        divergence_along_strict_steps _ (divergence_along_strict_steps _ esc ζ hz) σ hσ
      have up (t : Nat) : 0<U t := pos (s t)
      have zu (t : Nat) (i : Fin (e+1+k)) : dot (Z t i) (Z t i)=1 := unit (s t) i
      have cp (t : Nat) (i j : Fin (e+1+k)) (ne : i≠j) :
          (U t*U t)*dot (Z t i) (Z t j)≤K := cap (s t) _ _ ne
      have sd := positive_divergence_square U us
      have realEsc : AwgnSphere.TendsPositiveInfinity (fun t=>U t*U t) := by
        intro b
        obtain ⟨N,hN⟩ := sd b
        exact ⟨N,fun t ht=>Std.le_of_lt (hN t ht)⟩
      obtain ⟨vu,vo⟩ := AwgnSphere.converging_unit_code_limit Z V (fun t=>U t*U t) K K0 zu lim realEsc
        (fun i j ne=>⟨0,fun t _=>cp t i j ne⟩)
      obtain ⟨L,O,cover,conn,ort⟩ := unrestricted_components V vu vo
      obtain ⟨C⟩ := rank_origins_exists O conn
      classical
      by_cases reg : C.regularBlocks=[]
      · obtain ⟨τ,_,done⟩ := indexed_all_singular_subsequence_lower hk rfl Z U K us K0 cp V lim
          C cover ort reg φ φ0 φ1
        exact ⟨fun t=>σ (τ t),done⟩
      · let p := countSites C.regularBlocks
        let a := e+1-p
        have pp : 0<p := by
          cases eq : C.regularBlocks with
          | nil => exact False.elim (reg eq)
          | cons B M =>
            have bm : B∈C.regularBlocks := by rw [eq]; exact List.mem_cons_self
            have nz := (conn B (C.whole_reorder.symm.subset (List.mem_append_left _ bm))).nonempty
            change 0<countSites C.regularBlocks
            rw [eq]
            change 0<B.count+countSites M
            omega
        have pd : p≤e+1 := ambient_dimension_bound (gathered C.regularBlocks)
          (C.split_kept_independence ort).1
        have sm : p+(a+k)=e+1+k := by dsimp [a]; omega
        have sh : p+a=e+1 := by dsimp [a]; omega
        have aLess : a<e.succ := by dsimp [a]; omega
        refine ⟨σ,?_⟩
        exact lower_after_deleting_indexed_regular_frame_thin C cover ort rfl sm sh
          Z U K (4*((k:R)*(k:R)-(k:R))) lim us up K0 zu vu vo cp φ φ0 φ1 (ih a aLess)

end AwgnD21.GeneralSequentialLower
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local assumption: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected dependency {ax} in {name}"
      n := n + 1
  logInfo m!"audited {n} local declarations"
