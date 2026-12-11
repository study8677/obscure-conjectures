import AWGNThreeGuardDisjointSupportRoutes
import AWGNSingleUnusedPolarRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum)

theorem three_distinct_guards_cover_indices (i j l : Fin 3)
    (ij : i≠j) (il : i≠l) (jl : j≠l) : ∀ a : Fin 3,a=i∨a=j∨a=l := by
  intro a
  by_cases ai : a=i
  · exact Or.inl ai
  by_cases aj : a=j
  · exact Or.inr (Or.inl aj)
  right;right
  apply Fin.ext
  have hi:=i.isLt
  have hj:=j.isLt
  have hl:=l.isLt
  have ha:=a.isLt
  have IJ : i.val≠j.val := fun e=>ij (Fin.ext e)
  have IL : i.val≠l.val := fun e=>il (Fin.ext e)
  have JL : j.val≠l.val := fun e=>jl (Fin.ext e)
  have AI : a.val≠i.val := fun e=>ai (Fin.ext e)
  have AJ : a.val≠j.val := fun e=>aj (Fin.ext e)
  omega

theorem three_guard_singleton_coordinates {d : Nat} (G : Fin 3→Fin d→R) (c : Fin 3→R)
    (l : Fin 3) (zero : ∀ a,a≠l→c a=0) :
    coordinates G c=(fun t=>c l*G l t) := by
  funext t
  change finSum (fun a=>c a*G a t)=_
  have eq : (fun a=>c a*G a t)=(fun a=>if a=l then c l*G l t else 0) := by
    funext a
    split
    · rename_i h;subst a;rfl
    · rename_i h;rw [zero a h,AwgnFieldToolkit.zero_mul]
  rw [eq,AwgnFieldProjection.finSum_single (fun _=>c l*G l t)]

set_option maxHeartbeats 6500000 in
theorem three_guard_two_fixed_perp_is_free_ray {d : Nat}
    (G : Fin 3→Fin d→R) (gp : ∀ i,0<dot (G i) (G i))
    (go : ∀ i j,i≠j→dot (G i) (G j)=0)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (c : Fin 3→R) (c0 : ∀ i,0≤c i) (x : Fin d→R)
    (xe : x=(fun t=> -(coordinates G c t))) (xi : dot (G i) x=0) (xj : dot (G j) x=0) :
    ∃ r:R,0≤r ∧ ∀ t,x t= -(r*G l t) := by
  have cz (a : Fin 3) (ha : dot (G a) x=0) : c a=0 := by
    rw [xe,show (fun t=> -(coordinates G c t))=(fun t=>(-1:R)*coordinates G c t)
      by funext t;grind only,dot_scale_right_real,AwgnFieldProjection.dot_coordinates] at ha
    have e : (fun b=>c b*dot (G a) (G b))=(fun b=>if b=a then c a*dot (G a) (G a) else 0) := by
      funext b
      split
      · rename_i h;subst b;rfl
      · rename_i h;rw [go a b (Ne.symm h),AwgnFieldToolkit.mul_zero]
    rw [e,AwgnFieldProjection.finSum_single (fun _=>c a*dot (G a) (G a))] at ha
    by_cases h : c a=0
    · exact h
    · have Q := c0 a
      have Q' := gp a
      have F := AwgnFieldToolkit.mul_pos (show 0<c a by grind only) Q'
      grind only
  have cz' a (ne : a≠l) : c a=0 := by
    rcases three_distinct_guards_cover_indices i j l ij il jl a with h|h|h
    · rw [h];exact cz i xi
    · rw [h];exact cz j xj
    · exact False.elim (ne h)
  exact ⟨c l,c0 l,fun t=>by rw [xe,three_guard_singleton_coordinates G c l cz']⟩

theorem three_guard_two_fixed_perp_negative_free_ray {h : Nat}
    (Head : Fin h→Fin (h+3)→R) (HI : CoordinateIndependent Head)
    (G : Fin 3→Fin (h+3)→R) (GI : CoordinateIndependent G)
    (HG : ∀ i j,dot (Head i) (G j)=0)
    (gp : ∀ i,0<dot (G i) (G i)) (go : ∀ i j,i≠j→dot (G i) (G j)=0)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (x : Fin (h+3)→R) (xN : ∀ i,dot (Head i) x=0)
    (xi : dot (G i) x=0) (xj : dot (G j) x=0) (xl : dot (G l) x≤0) :
    ∃ r:R,0≤r ∧ ∀ t,x t= -(r*G l t) := by
  have xp a : dot (G a) x≤0 := by
    rcases three_distinct_guards_cover_indices i j l ij il jl a with h|h|h
    · rw [h,xi];exact AwgnFieldToolkit.le_refl
    · rw [h,xj];exact AwgnFieldToolkit.le_refl
    · rwa [h]
  obtain ⟨c,c0,xe,_⟩ := ambient_full_polar_negative_cone Head HI G GI HG
    (fun i j h=>by rw [go i j h];exact AwgnFieldToolkit.le_refl) x xN xp
  exact three_guard_two_fixed_perp_is_free_ray G gp go i j l ij il jl c c0 x xe xi xj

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
