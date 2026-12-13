import Target


private theorem ramseyResidue_add_period {p : ℝ} (hp : p ≠ 0) (x : ℝ) (z : ℤ) :
    ramseyResidue p (x + z*p) = ramseyResidue p x := by
  have hdiv : (x + (z : ℝ)*p)/p = x/p + z := by
    field_simp [hp]
  unfold ramseyResidue
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

theorem ramseyCenteredIndex_bound {N k : ℕ} (hk : k ≤ N) :
    k*(N-k) ≤ N^2/4 := by
  have hsum : k+(N-k)=N := Nat.add_sub_of_le hk
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have hsumR : (k : ℝ) + ((N-k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  have h : (k : ℝ) * ((N-k : ℕ) : ℝ) * 4 ≤ (N : ℝ)^2 := by
    rw [← hsumR]
    nlinarith [sq_nonneg ((k : ℝ)-((N-k : ℕ) : ℝ))]
  exact_mod_cast h


private def ramseyAdjacentGaps (xs : List ℝ) : List ℝ :=
  (xs.zip xs.tail).map fun pq => pq.2 - pq.1

private theorem ramseyMaxFold_le_iff (xs : List ℝ) (a b : ℝ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ z ∈ xs, z ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons]
    tauto

private theorem ramseyAdjacentGaps_cons (a b : ℝ) (xs : List ℝ) :
    ramseyAdjacentGaps (a :: b :: xs) = (b - a) :: ramseyAdjacentGaps (b :: xs) := rfl

private theorem ramseyList_cover (a : ℝ) (xs : List ℝ) (G : ℝ)
    (hG : ∀ z ∈ ramseyAdjacentGaps (a :: xs), z ≤ G)
    (x : ℝ) (hax : a ≤ x) (hxl : x < (a :: xs).getLastD 0) :
    ∃ y ∈ a :: xs, x < y ∧ y ≤ x + G := by
  induction xs generalizing a with
  | nil => simp at hxl; linarith
  | cons b xs ih =>
    rw [ramseyAdjacentGaps_cons, List.forall_mem_cons] at hG
    by_cases hxb : x < b
    · exact ⟨b, by simp, hxb, by linarith [hG.1]⟩
    · have hxl' : x < (b :: xs).getLastD 0 := by simpa using hxl
      obtain ⟨y, hy, hxy, hyG⟩ := ih b hG.2 (le_of_not_gt hxb) hxl'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy, hyG⟩

private theorem ramseyResidue_bounds {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ ramseyResidue p x ∧ ramseyResidue p x < p := by
  unfold ramseyResidue
  exact ⟨Int.sub_floor_div_mul_nonneg x hp, Int.sub_floor_div_mul_lt x hp⟩

private def ramseyListGap (p : ℝ) (xs : List ℝ) : ℝ :=
  (ramseyAdjacentGaps xs ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

private theorem ramseyListGap_le_iff (p : ℝ) (xs : List ℝ) (G : ℝ) :
    ramseyListGap p xs ≤ G ↔
      0 ≤ G ∧ (∀ z ∈ ramseyAdjacentGaps xs, z ≤ G) ∧
        p + xs.headD 0 - xs.getLastD 0 ≤ G := by
  simp [ramseyListGap, ramseyMaxFold_le_iff, and_assoc]

private theorem ramseyPeriodic_cover {p : ℝ} (hp : 0 < p) (a : ℝ) (xs : List ℝ)
    (x : ℝ) :
    ∃ y ∈ a :: xs, ∃ n : ℤ, x < y + n*p ∧ y + n*p ≤ x + ramseyListGap p (a :: xs) := by
  let G := ramseyListGap p (a :: xs)
  have hG := (ramseyListGap_le_iff p (a :: xs) G).mp le_rfl
  let n : ℤ := ⌊(x-a)/p⌋
  let r : ℝ := x - n*p
  have hr : a ≤ r ∧ r < a+p := by
    have e : ramseyResidue p (x-a) = r-a := by unfold ramseyResidue r n; ring
    have h := ramseyResidue_bounds hp (x-a)
    rw [e] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_cases hrl : r < (a :: xs).getLastD 0
  · obtain ⟨y, hy, hry, hyG⟩ := ramseyList_cover a xs G hG.2.1 r hr.1 hrl
    exact ⟨y, hy, n, by dsimp [r] at hry; linarith, by dsimp [r] at hyG; linarith⟩
  · have hwrap := hG.2.2
    simp only [List.headD_cons] at hwrap
    refine ⟨a, by simp, n+1, ?_, ?_⟩ <;> push_cast
    · dsimp [r] at hr
      linarith [hr.2]
    · have hh := le_of_not_gt hrl
      dsimp [r] at hh
      linarith

private theorem ramseySortedAdjacent_empty {xs : List ℝ} (hs : xs.Pairwise (· ≤ ·))
    {a b : ℝ} (hab : (a,b) ∈ xs.zip xs.tail) :
    a ∈ xs ∧ b ∈ xs ∧ ∀ y ∈ xs, ¬ (a < y ∧ y < b) := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hab
  have hi' : i + 1 < xs.length := by
    simp only [List.length_zip, Nat.lt_min, List.length_tail] at hi
    omega
  have hzip : (xs[i], xs[i+1]) = (a,b) := by
    simpa only [List.getElem_zip, List.getElem_tail] using h
  obtain ⟨ha, hb⟩ := Prod.mk.inj hzip
  subst a
  subst b
  refine ⟨List.getElem_mem _, List.getElem_mem _, ?_⟩
  intro y hy hy'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hmon : ∀ (s t : ℕ) (hs' : s < xs.length) (ht' : t < xs.length), s ≤ t →
      xs[s] ≤ xs[t] := by
    intro s t hsp htp hst
    rcases eq_or_lt_of_le hst with rfl | hst
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hs s t hsp htp hst
  by_cases hj' : j ≤ i
  · exact (not_lt_of_ge (hmon j i hj (by omega) hj')) hy'.1
  · exact (not_lt_of_ge (hmon (i+1) j hi' hj (by omega))) hy'.2

private theorem ramseyListGap_le_of_cover {p G : ℝ} (hp : 0 < p) (hG : 0 ≤ G)
    (a : ℝ) (xs : List ℝ) (hs : (a :: xs).Pairwise (· ≤ ·))
    (hbounds : ∀ y ∈ a :: xs, 0 ≤ y ∧ y < p)
    (hcover : ∀ x : ℝ, ∃ y ∈ a :: xs, ∃ n : ℤ, x < y+n*p ∧ y+n*p ≤ x+G) :
    ramseyListGap p (a :: xs) ≤ G := by
  apply (ramseyListGap_le_iff _ _ _).mpr
  refine ⟨hG, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨l,r⟩, hlr, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hl, hr, hempty⟩ := ramseySortedAdjacent_empty hs hlr
    obtain ⟨y, hy, n, hly, hyG⟩ := hcover l
    suffices r ≤ y + n*p by dsimp; linarith
    by_contra! hyr
    have hn : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hn | hn
      · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have hh := mul_le_mul_of_nonneg_right hn' hp.le
        linarith [(hbounds y hy).2, (hbounds l hl).1]
      · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hh := mul_le_mul_of_nonneg_right hn' hp.le
        linarith [(hbounds y hy).1, (hbounds r hr).2]
    subst n
    simp at hly hyr
    exact hempty y hy ⟨hly, hyr⟩
  · let last := (a :: xs).getLastD 0
    obtain ⟨y, hy, n, hly, hyG⟩ := hcover last
    have hyLast : y ≤ last := by
      dsimp only [last]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
      exact hs.rel_getLast hy
    have hn : 1 ≤ n := by
      by_contra! hn
      have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
      have hh := mul_nonpos_of_nonpos_of_nonneg hn' hp.le
      linarith
    have hay : a ≤ y := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 y hy
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hn' hp.le
    change p + a - last ≤ G
    linarith

private noncomputable def ramseyPoints (p : ℝ) (M : ℕ) (f : ℕ → ℝ) : Finset ℝ :=
  (Finset.range M).image fun k => ramseyResidue p (f k)

private theorem ramseyPoints_coverage {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M)
    (f : ℕ → ℝ) (x : ℝ) :
    ∃ k < M, ∃ n : ℤ, x < f k+n*p ∧ f k+n*p ≤
      x + ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) := by
  let xs := (ramseyPoints p M f).sort (· ≤ ·)
  have hmem : ramseyResidue p (f 0) ∈ xs := by
    simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range]
    exact ⟨0, hM, rfl⟩
  cases hxs : xs with
  | nil => simp [hxs] at hmem
  | cons a tail =>
      obtain ⟨y, hy, n, hxy, hyG⟩ := ramseyPeriodic_cover hp a tail x
      have hy' : y ∈ xs := by simpa only [hxs] using hy
      simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range] at hy'
      obtain ⟨k, hk, rfl⟩ := hy'
      refine ⟨k, hk, n-⌊f k / p⌋, ?_, ?_⟩
      · unfold ramseyResidue at hxy
        push_cast
        linarith
      · unfold ramseyResidue at hyG
        change f k + (↑(n - ⌊f k / p⌋) : ℝ) * p ≤ x + ramseyListGap p xs
        rw [hxs]
        push_cast
        linarith

private theorem ramseyPoints_bound_of_coverage {p G : ℝ} (hp : 0 < p) (hG : 0 ≤ G)
    {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (hcover : ∀ x : ℝ, ∃ k < M, ∃ n : ℤ, x < f k+n*p ∧ f k+n*p ≤ x+G) :
    ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) ≤ G := by
  let xs := (ramseyPoints p M f).sort (· ≤ ·)
  have hmem (y : ℝ) : y ∈ xs ↔ ∃ k < M, ramseyResidue p (f k) = y := by
    simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range]
  have hs : xs.Pairwise (· ≤ ·) :=
    (ramseyPoints p M f).pairwise_sort (· ≤ ·)
  change ramseyListGap p xs ≤ G
  cases hxs : xs with
  | nil =>
    have h := (hmem _).mpr ⟨0, hM, rfl⟩
    simp [hxs] at h
  | cons a tail =>
    apply ramseyListGap_le_of_cover hp hG a tail (hxs ▸ hs)
    · intro y hy
      have hy' : y ∈ xs := hxs.symm ▸ hy
      obtain ⟨k, _, rfl⟩ := (hmem _).mp hy'
      exact ramseyResidue_bounds hp _
    · intro x
      obtain ⟨k, hk, n, hxy, hyG⟩ := hcover x
      have hr := (hmem _).mpr ⟨k, hk, rfl⟩
      refine ⟨ramseyResidue p (f k), hxs ▸ hr, n + ⌊f k / p⌋, ?_, ?_⟩
      · unfold ramseyResidue
        push_cast
        linarith
      · unfold ramseyResidue
        push_cast
        linarith

private theorem ramseyCircleGap_eq_points (p : ℝ) (M : ℕ) (u β : ℝ) :
    ramseyCircleGap p M u β =
      ramseyListGap p ((ramseyPoints p M (fun k => -u*(k : ℝ)^2-β*k)).sort (· ≤ ·)) := by
  classical
  simp only [ramseyCircleGap, ramseyListGap, ramseyAdjacentGaps, ramseyPoints, Finset.bind_def,
    Finset.pure_def, Finset.sup_singleton_apply, Finset.image_image, Function.comp_def]

private theorem ramseyCircleGap_le {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M) (u β : ℝ) :
    ramseyCircleGap p M u β ≤ p := by
  rw [ramseyCircleGap_eq_points]
  apply ramseyPoints_bound_of_coverage hp hp.le hM
  intro x
  let n : ℤ := ⌊x / p⌋
  have h := ramseyResidue_bounds hp x
  change 0 ≤ x - (n : ℝ) * p ∧ x - (n : ℝ) * p < p at h
  refine ⟨0, hM, n+1, ?_, ?_⟩ <;> push_cast <;> simp <;> linarith [h.1, h.2]

private theorem ramseyPoints_perturb {p D c : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    {M : ℕ} (hM : 0 < M) (f g : ℕ → ℝ)
    (hshift : ∀ k < M, c ≤ g k-f k ∧ g k-f k ≤ c+D) :
    ramseyListGap p ((ramseyPoints p M g).sort (· ≤ ·)) ≤
      ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) + D := by
  let G := ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·))
  have hG : 0 ≤ G := ((ramseyListGap_le_iff _ _ G).mp le_rfl).1
  apply ramseyPoints_bound_of_coverage hp (add_nonneg hG hD) hM
  intro x
  obtain ⟨k, hk, n, hxy, hyG⟩ := ramseyPoints_coverage hp hM f (x-c)
  have h := hshift k hk
  exact ⟨k, hk, n, by linarith [h.1], by linarith [h.2]⟩

private theorem ramseyMaxGap_le_add {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M)
    (u v : ℝ) :
    ramseyMaxGap p M v ≤ ramseyMaxGap p M u + (((M-1)^2/4 : ℕ) : ℝ)*|v-u| := by
  let N := M-1
  let C : ℝ := ((N^2/4 : ℕ) : ℝ)
  let δ := v-u
  let D := C * |δ|
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := mul_nonneg hC (abs_nonneg δ)
  have hupper : BddAbove (Set.range fun β : ℝ => ramseyCircleGap p M u β) :=
    ⟨p, by rintro _ ⟨β,rfl⟩; exact ramseyCircleGap_le hp hM u β⟩
  change sSup (Set.range fun β : ℝ => ramseyCircleGap p M v β) ≤ ramseyMaxGap p M u + D
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β,rfl⟩
  let βu := β + δ*(N : ℝ)
  let f : ℕ → ℝ := fun k => -u*(k : ℝ)^2-βu*k
  let g : ℕ → ℝ := fun k => -v*(k : ℝ)^2-β*k
  have findShift : ∃ c : ℝ, ∀ k < M, c ≤ g k - f k ∧ g k - f k ≤ c+D := by
    have hindex (k : ℕ) (hk : k < M) :
        0 ≤ (k : ℝ)*((N : ℝ)-k) ∧ (k : ℝ)*((N : ℝ)-k) ≤ C := by
      have hkN : k ≤ N := by dsimp [N]; omega
      rw [← Nat.cast_sub hkN]
      refine ⟨by positivity, ?_⟩
      dsimp only [C]
      exact_mod_cast ramseyCenteredIndex_bound hkN
    have hcalc (k : ℕ) : g k - f k = δ * ((k : ℝ)*((N : ℝ)-k)) := by
      dsimp [f, g, βu, δ]
      ring
    by_cases hδ : 0 ≤ δ
    · refine ⟨0, fun k hk => ?_⟩
      rw [hcalc, zero_add]
      obtain ⟨hlo,hhi⟩ := hindex k hk
      refine ⟨mul_nonneg hδ hlo, ?_⟩
      dsimp only [D]
      rw [abs_of_nonneg hδ, mul_comm C]
      exact mul_le_mul_of_nonneg_left hhi hδ
    · refine ⟨-D, fun k hk => ?_⟩
      rw [hcalc, neg_add_cancel]
      obtain ⟨hlo,hhi⟩ := hindex k hk
      have hδ' := le_of_not_ge hδ
      refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg hδ' hlo⟩
      dsimp only [D]
      rw [abs_of_nonpos hδ', mul_neg, neg_neg, mul_comm C]
      exact mul_le_mul_of_nonpos_left hhi hδ'
  obtain ⟨c,hc⟩ := findShift
  have hgap := ramseyPoints_perturb hp hD hM f g hc
  change ramseyCircleGap p M v β ≤ ramseyMaxGap p M u + D
  calc
    ramseyCircleGap p M v β ≤ ramseyCircleGap p M u βu + D := by
      rw [ramseyCircleGap_eq_points p M v β, ramseyCircleGap_eq_points p M u βu]
      exact hgap
    _ ≤ ramseyMaxGap p M u + D := by
      exact add_le_add_left (le_csSup hupper ⟨βu, rfl⟩) D


private def ramseyLiftCover (p q cap : ℝ) (count : ℕ) : Prop :=
  ∀ β x : ℝ, ∃ k : Fin count, ∃ z : ℤ,
    x < -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ∧
    -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ≤ x + cap


def ramseyLiftValue {count : ℕ} (p q β : ℝ) (a : Fin count × ℤ) : ℝ :=
  -q * (a.1.val : ℝ)^2 - β * a.1.val + (a.2 : ℝ) * p

private theorem ramseyLift_pathHit {count : ℕ} (f : Fin count × ℤ → ℝ) (cap x : ℝ)
    (start : Fin count × ℤ) (path : List (Fin count × ℤ))
    (hPath : (start :: path).IsChain (fun a b => f b - f a ≤ cap))
    (hStart : f start ≤ x) (hLast : x < f ((start :: path).getLast (by simp))) :
    ∃ a ∈ start :: path, x < f a ∧ f a ≤ x+cap := by
  induction path generalizing start with
  | nil => simp at hLast; linarith
  | cons next rest ih =>
    rw [List.isChain_cons_cons] at hPath
    by_cases hNext : x < f next
    · exact ⟨next, by simp, hNext, by linarith [hPath.1]⟩
    · have hLast' : x < f ((next :: rest).getLast (by simp)) := by simpa using hLast
      obtain ⟨a, ha, ha₁, ha₂⟩ := ih next hPath.2 (le_of_not_gt hNext) hLast'
      exact ⟨a, List.mem_cons_of_mem _ ha, ha₁, ha₂⟩

private theorem ramseyLift_gap_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (a b : Fin count × ℤ)
    (hL : ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap)
    (hU : ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap) :
    ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap := by
  let s : ℝ := (a.1.val : ℝ) - b.1.val
  have h_affine (z : ℝ) :
      ramseyLiftValue p q β b - ramseyLiftValue p q β a =
      ramseyLiftValue p q z b - ramseyLiftValue p q z a + (β-z)*s := by
    unfold ramseyLiftValue s
    ring
  rcases le_or_gt 0 s with hs | hs
  · rw [h_affine u]
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) hs
    linarith
  · rw [h_affine l]
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) hs.le
    linarith

private theorem ramseyLift_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (path : List (Fin count × ℤ))
    (hL : path.IsChain (fun a b => ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap))
    (hU : path.IsChain (fun a b => ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap)) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap) := by
  induction path with
  | nil => simp
  | cons a path ih =>
    cases path with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons] at hL hU ⊢
      exact ⟨ramseyLift_gap_between hlo hhi a b hL.1 hU.1, ih hL.2 hU.2⟩


structure RamseyCell (count : ℕ) where
  upper : ℚ
  interior : List (Fin count × ℤ)

private def ramseyCellPath {count : ℕ} (zero : Fin count) (c : RamseyCell count) :
    List (Fin count × ℤ) := (zero,0) :: (c.interior ++ [(zero,1)])

private def ramseyRatLift {count : ℕ} (p q β : ℚ) (a : Fin count × ℤ) : ℚ :=
  -q * (a.1.val : ℚ)^2 - β * a.1.val + (a.2 : ℚ) * p

private def ramseyEdgeCheck {count : ℕ} (p q cap β : ℚ) :
    List (Fin count × ℤ) → Bool
  | a :: b :: xs =>
    decide (ramseyRatLift p q β b - ramseyRatLift p q β a ≤ cap) &&
      ramseyEdgeCheck p q cap β (b :: xs)
  | _ => true

private theorem ramseyEdgeCheck_sound {count : ℕ} {p q cap β : ℚ}
    {path : List (Fin count × ℤ)} (h : ramseyEdgeCheck p q cap β path = true) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction path with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons]
      simp only [ramseyEdgeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      have hgap := h.1
      have hcast : ((ramseyRatLift p q β b - ramseyRatLift p q β a : ℚ) : ℝ) ≤
          (cap : ℝ) := by exact_mod_cast hgap
      refine ⟨?_, ih h.2⟩
      simpa only [ramseyRatLift, ramseyLiftValue, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_add] using hcast

def ramseyCellCheck {count : ℕ} (p q cap upper : ℚ) (zero : Fin count) :
    ℚ → List (RamseyCell count) → Bool
  | lower, [] => decide (lower = upper)
  | lower, c :: cs =>
    ramseyEdgeCheck p q cap lower (ramseyCellPath zero c) &&
      ramseyEdgeCheck p q cap c.upper (ramseyCellPath zero c) &&
      ramseyCellCheck p q cap upper zero c.upper cs

theorem ramseyCellCheck_append {count : ℕ} {p q cap lower middle upper : ℚ}
    {zero : Fin count} {left right : List (RamseyCell count)}
    (hL : ramseyCellCheck p q cap middle zero lower left = true)
    (hR : ramseyCellCheck p q cap upper zero middle right = true) :
    ramseyCellCheck p q cap upper zero lower (left ++ right) = true := by
  induction left generalizing lower with
  | nil =>
    have h : lower = middle := by simpa [ramseyCellCheck] using hL
    subst lower
    exact hR
  | cons c cs ih =>
    simp only [List.cons_append, ramseyCellCheck, Bool.and_eq_true] at hL ⊢
    exact ⟨hL.1, ih hL.2⟩

private theorem ramseyCellAt {count : ℕ} {p q cap lower : ℚ} (zero : Fin count)
    {cs : List (RamseyCell count)} (hc : ramseyCellCheck p q cap p zero lower cs = true)
    {β : ℝ} (hblo : (lower : ℝ) ≤ β) (hbhi : β < (p : ℝ)) :
    ∃ c : RamseyCell count,
      (ramseyCellPath zero c).IsChain
        (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction cs generalizing lower with
  | nil =>
    have he : lower = p := by simpa [ramseyCellCheck] using hc
    subst lower
    exact (not_lt_of_ge hblo hbhi).elim
  | cons c cs ih =>
    simp only [ramseyCellCheck, Bool.and_eq_true] at hc
    by_cases h : β ≤ (c.upper : ℝ)
    · refine ⟨c, ramseyLift_between hblo h _ ?_ ?_⟩
      · exact ramseyEdgeCheck_sound hc.1.1
      · exact ramseyEdgeCheck_sound hc.1.2
    · exact ih hc.2 (le_of_not_ge h)

theorem ramseyLiftCover_of_cells {count : ℕ} {p q cap : ℚ} (hp : (0:ℚ) < p)
    (zero : Fin count) (hz : zero.val = 0) {cs : List (RamseyCell count)}
    (hcert : ramseyCellCheck p q cap p zero 0 cs = true) :
    ramseyLiftCover p q cap count := by
  intro β x
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let v : ℤ := ⌊β / (p : ℝ)⌋
  let b : ℝ := β - (v : ℝ)*p
  let w : ℤ := ⌊x / (p : ℝ)⌋
  let r : ℝ := x - (w : ℝ)*p
  have hb₀ : (0 : ℝ) ≤ b := Int.sub_floor_div_mul_nonneg _ hpR
  have hbp : b < p := Int.sub_floor_div_mul_lt _ hpR
  have hr₀ : (0 : ℝ) ≤ r := Int.sub_floor_div_mul_nonneg _ hpR
  have hrp : r < p := Int.sub_floor_div_mul_lt _ hpR
  obtain ⟨cell,hcell⟩ := ramseyCellAt zero hcert (by simpa using hb₀) hbp
  have hlo : ramseyLiftValue p q b (zero, 0) ≤ r := by
    simpa [ramseyLiftValue, hz] using hr₀
  have hhi : r < ramseyLiftValue p q b
      (((zero,0) :: (cell.interior ++ [(zero,1)])).getLast (by simp)) := by
    simpa [ramseyLiftValue, hz] using hrp
  obtain ⟨⟨k,z⟩,_,h₁,h₂⟩ :=
    ramseyLift_pathHit (ramseyLiftValue p q b) cap r (zero,0) _ hcell hlo hhi
  refine ⟨k,z+v*(k.val : ℤ)+w, ?_, ?_⟩
  · dsimp [ramseyLiftValue, r, b] at h₁
    push_cast
    nlinarith
  · dsimp [ramseyLiftValue, r, b] at h₂
    push_cast
    nlinarith


theorem ramseyBound_of_numericCover (p q cap : ℚ) (m : ℕ)
    (hp : (0 : ℝ) < p) (hm : 0 < m) (hc : (0 : ℝ) ≤ cap)
    (hcover : ramseyLiftCover p q cap m) :
    ramseyMaxGap p m q ≤ cap := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β,rfl⟩
  change ramseyCircleGap p m q β ≤ cap
  rw [ramseyCircleGap_eq_points]
  apply ramseyPoints_bound_of_coverage hp hc hm
  intro x
  obtain ⟨k,z,hu,hv⟩ := hcover β x
  exact ⟨k.val,k.isLt,z,hu,hv⟩

theorem ramsey22Witness {p q beta left right cap : ℝ}
    (hp : 0 < p) (hleft : 0 ≤ left) (hright : right ≤ p) (width : right - left = cap)
    (canonical : ∀ k : Fin 22, ∃ w : ℤ,
      0 ≤ ramseyLiftValue p q beta (k,w) ∧ ramseyLiftValue p q beta (k,w) < p ∧
      (ramseyLiftValue p q beta (k,w) ≤ left ∨ right ≤ ramseyLiftValue p q beta (k,w))) :
    cap ≤ ramseyMaxGap p 22 q := by
  have bounded : BddAbove (Set.range (ramseyCircleGap p 22 q)) :=
    ⟨p, by rintro _ ⟨t,rfl⟩; exact ramseyCircleGap_le hp (by decide) _ _⟩
  have hgap : cap ≤ ramseyCircleGap p 22 q beta := by
    by_contra! h
    rw [ramseyCircleGap_eq_points] at h
    obtain ⟨k,hk,z,hl,hu⟩ := ramseyPoints_coverage hp
      (by decide : 0 < 22) (fun k => -q*(k : ℝ)^2-beta*(k : ℝ)) left
    obtain ⟨w,hw₀,hw₁,hw₂⟩ := canonical ⟨k,hk⟩
    dsimp [ramseyLiftValue] at hw₀ hw₁ hw₂
    rcases lt_trichotomy z w with hzw | hzw | hzw
    · have order : (z:ℝ)+1 ≤ w := by exact_mod_cast (show z+1≤w by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr order) hp.le]
    · subst z
      rcases hw₂ with hsmall | hlarge <;> linarith
    · have order : (w:ℝ)+1 ≤ z := by exact_mod_cast (show w+1≤z by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr order) hp.le]
  exact hgap.trans (le_csSup bounded ⟨beta, rfl⟩)

theorem ramseySlab (lo hi : ℝ)
    (h : ramseyMaxGap 33 22 ((lo+hi)/2) ≤ 8 - 55*(hi-lo)) :
    ∀ u ∈ Set.Icc lo hi, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  have delta : |u-(lo+hi)/2| ≤ (hi-lo)/2 :=
    abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hp := ramseyMaxGap_le_add (by norm_num : (0:ℝ) < 33) (M := 22) (by decide) ((lo+hi)/2) u
  norm_num at hp
  linarith

theorem ramseyJoinSlabs {a b c : ℝ}
    (left : ∀ u ∈ Set.Icc a b, ramseyMaxGap 33 22 u ≤ 8)
    (right : ∀ u ∈ Set.Icc b c, ramseyMaxGap 33 22 u ≤ 8) :
    ∀ u ∈ Set.Icc a c, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  rcases le_total u b with h | h
  · exact left u ⟨hu.1,h⟩
  · exact right u ⟨h,hu.2⟩
