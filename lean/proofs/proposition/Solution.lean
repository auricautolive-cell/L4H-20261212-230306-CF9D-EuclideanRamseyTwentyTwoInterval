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


private def ramseyLiftValue {count : ℕ} (p q β : ℝ) (a : Fin count × ℤ) : ℝ :=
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


private structure RamseyCell (count : ℕ) where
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

private def ramseyCellCheck {count : ℕ} (p q cap upper : ℚ) (zero : Fin count) :
    ℚ → List (RamseyCell count) → Bool
  | lower, [] => decide (lower = upper)
  | lower, c :: cs =>
    ramseyEdgeCheck p q cap lower (ramseyCellPath zero c) &&
      ramseyEdgeCheck p q cap c.upper (ramseyCellPath zero c) &&
      ramseyCellCheck p q cap upper zero c.upper cs

private theorem ramseyCellCheck_append {count : ℕ} {p q cap lower middle upper : ℚ}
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

private theorem ramseyLiftCover_of_cells {count : ℕ} {p q cap : ℚ} (hp : (0:ℚ) < p)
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


private theorem ramseyBound_of_numericCover (p q cap : ℚ) (m : ℕ)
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

private theorem ramsey22Witness {p q beta left right cap : ℝ}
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

private theorem ramseySlab (lo hi : ℝ)
    (h : ramseyMaxGap 33 22 ((lo+hi)/2) ≤ 8 - 55*(hi-lo)) :
    ∀ u ∈ Set.Icc lo hi, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  have delta : |u-(lo+hi)/2| ≤ (hi-lo)/2 :=
    abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hp := ramseyMaxGap_le_add (by norm_num : (0:ℝ) < 33) (M := 22) (by decide) ((lo+hi)/2) u
  norm_num at hp
  linarith

private theorem ramseyJoinSlabs {a b c : ℝ}
    (left : ∀ u ∈ Set.Icc a b, ramseyMaxGap 33 22 u ≤ 8)
    (right : ∀ u ∈ Set.Icc b c, ramseyMaxGap 33 22 u ≤ 8) :
    ∀ u ∈ Set.Icc a c, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  rcases le_total u b with h | h
  · exact left u ⟨hu.1,h⟩
  · exact right u ⟨h,hu.2⟩

private def gap29Paths0 : List (RamseyCell 22) := [
  ⟨(43/90), [(7,1), (10,2), (21,8), (18,6), (6,1), (12,3), (16,5), (14,4), (5,1), (9,2), (19,7), (4,1), (3,1), (11,3), (8,2), (17,6), (2,1), (20,8), (1,1), (13,4), (15,5)]⟩,
  ⟨(2/3), [(21,8), (7,1), (18,6), (10,2), (6,1), (16,5), (12,3), (14,4), (19,7), (9,2), (5,1), (4,1), (17,6), (11,3), (20,8), (8,2), (3,1), (15,5), (13,4), (2,1), (1,1)]⟩,
  ⟨(115/114), [(10,2), (16,5), (12,3), (6,1), (14,4), (19,7), (9,2), (5,1), (17,6), (20,8), (4,1), (11,3), (8,2), (15,5), (13,4), (3,1), (21,9), (2,1), (1,1), (18,7), (7,2)]⟩,
  ⟨(133/90), [(19,7), (12,3), (14,4), (6,1), (9,2), (20,8), (17,6), (5,1), (11,3), (15,5), (21,9), (13,4), (4,1), (8,2), (18,7), (3,1), (2,1), (10,3), (7,2), (16,6), (1,1)]⟩,
  ⟨(113/60), [(6,1), (17,6), (9,2), (21,9), (15,5), (5,1), (11,3), (13,4), (18,7), (8,2), (4,1), (3,1), (16,6), (10,3), (19,8), (7,2), (2,1), (14,5), (12,4), (1,1), (20,9)]⟩,
  ⟨(107/48), [(9,2), (21,9), (15,5), (11,3), (13,4), (18,7), (5,1), (8,2), (4,1), (19,8), (16,6), (10,3), (3,1), (7,2), (14,5), (12,4), (2,1), (20,9), (17,7), (1,1), (6,2)]⟩,
  ⟨(289/114), [(18,7), (11,3), (13,4), (5,1), (8,2), (19,8), (16,6), (4,1), (10,3), (14,5), (20,9), (12,4), (3,1), (7,2), (17,7), (21,10), (2,1), (1,1), (9,3), (6,2), (15,6)]⟩,
  ⟨(61/21), [(19,8), (5,1), (16,6), (8,2), (20,9), (14,5), (4,1), (10,3), (12,4), (17,7), (21,10), (7,2), (3,1), (2,1), (15,6), (9,3), (18,8), (6,2), (1,1), (13,5), (11,4)]⟩,
  ⟨(155/48), [(5,1), (8,2), (20,9), (14,5), (10,3), (21,10), (12,4), (17,7), (4,1), (7,2), (3,1), (18,8), (15,6), (9,3), (2,1), (6,2), (13,5), (11,4), (1,1), (19,9), (16,7)]⟩,
  ⟨(403/114), [(8,2), (5,1), (21,10), (14,5), (17,7), (10,3), (12,4), (4,1), (7,2), (18,8), (15,6), (3,1), (9,3), (13,5), (19,9), (11,4), (2,1), (6,2), (16,7), (20,10), (1,1)]⟩,
  ⟨(167/42), [(10,3), (18,8), (15,6), (4,1), (7,2), (19,9), (13,5), (9,3), (3,1), (11,4), (16,7), (20,10), (6,2), (2,1), (21,11), (14,6), (1,1), (17,8), (8,3), (5,2), (12,5)]⟩,
  ⟨(239/54), [(7,2), (4,1), (20,10), (13,5), (16,7), (9,3), (11,4), (21,11), (3,1), (6,2), (17,8), (14,6), (2,1), (8,3), (12,5), (18,9), (10,4), (1,1), (5,2), (15,7), (19,10)]⟩
]
private theorem gap29Paths0_checked :
    ramseyCellCheck 29 (1/2) (17/3) (239/54) (⟨0, by decide⟩ : Fin 22) 0
      gap29Paths0 = true := by decide +kernel

private def gap29Paths1 : List (RamseyCell 22) := [
  ⟨(517/114), [(7,2), (4,1), (20,10), (13,5), (16,7), (9,3), (21,11), (11,4), (3,1), (6,2), (17,8), (14,6), (2,1), (8,3), (12,5), (18,9), (10,4), (5,2), (1,1), (15,7), (19,10)]⟩,
  ⟨(121/24), [(7,2), (4,1), (11,4), (9,3), (17,8), (14,6), (3,1), (6,2), (18,9), (12,5), (8,3), (2,1), (10,4), (19,10), (15,7), (5,2), (1,1), (20,11), (21,12), (13,6), (16,8)]⟩,
  ⟨(97/18), [(4,1), (14,6), (18,9), (6,2), (3,1), (12,5), (19,10), (15,7), (8,3), (10,4), (20,11), (2,1), (21,12), (5,2), (16,8), (13,6), (1,1), (7,3), (11,5), (17,9), (9,4)]⟩,
  ⟨(50/9), [(14,6), (18,9), (19,10), (6,2), (3,1), (12,5), (15,7), (20,11), (8,3), (10,4), (21,12), (2,1), (16,8), (5,2), (13,6), (1,1), (7,3), (17,9), (11,5), (9,4), (4,2)]⟩,
  ⟨(163/27), [(19,10), (20,11), (12,5), (15,7), (6,2), (21,12), (3,1), (10,4), (8,3), (16,8), (13,6), (2,1), (5,2), (17,9), (11,5), (7,3), (1,1), (9,4), (18,10), (14,7), (4,2)]⟩,
  ⟨(115/18), [(6,2), (10,4), (16,8), (8,3), (3,1), (13,6), (17,9), (5,2), (2,1), (11,5), (18,10), (14,7), (7,3), (9,4), (19,11), (1,1), (20,12), (4,2), (21,13), (15,8), (12,6)]⟩,
  ⟨(59/9), [(6,2), (16,8), (10,4), (8,3), (3,1), (13,6), (17,9), (18,10), (5,2), (2,1), (11,5), (14,7), (19,11), (7,3), (9,4), (20,12), (1,1), (21,13), (15,8), (4,2), (12,6)]⟩,
  ⟨(106/15), [(8,3), (17,9), (13,6), (3,1), (18,10), (19,11), (11,5), (14,7), (5,2), (20,12), (21,13), (2,1), (9,4), (7,3), (15,8), (12,6), (1,1), (4,2), (16,9), (10,5), (6,3)]⟩,
  ⟨(133/18), [(19,11), (3,1), (20,12), (14,7), (21,13), (11,5), (5,2), (9,4), (15,8), (7,3), (2,1), (12,6), (16,9), (4,2), (1,1), (10,5), (17,10), (13,7), (6,3), (8,4), (18,11)]⟩,
  ⟨(139/18), [(14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (7,3), (2,1), (12,6), (16,9), (17,10), (4,2), (10,5), (1,1), (13,7), (18,11), (6,3), (8,4), (19,12), (20,13), (21,14)]⟩,
  ⟨(121/15), [(3,1), (15,8), (9,4), (5,2), (7,3), (16,9), (12,6), (2,1), (17,10), (18,11), (10,5), (13,7), (4,2), (19,12), (20,13), (1,1), (21,14), (8,4), (6,3), (14,8), (11,6)]⟩,
  ⟨(151/18), [(16,9), (9,4), (12,6), (5,2), (7,3), (17,10), (18,11), (2,1), (19,12), (13,7), (20,13), (21,14), (10,5), (4,2), (8,4), (14,8), (6,3), (1,1), (11,6), (15,9), (3,2)]⟩
]
private theorem gap29Paths1_checked :
    ramseyCellCheck 29 (1/2) (17/3) (151/18) (⟨0, by decide⟩ : Fin 22) (239/54)
      gap29Paths1 = true := by decide +kernel

private def gap29Paths2 : List (RamseyCell 22) := [
  ⟨(685/78), [(12,6), (17,10), (5,2), (7,3), (18,11), (19,12), (20,13), (21,14), (13,7), (2,1), (10,5), (14,8), (4,2), (8,4), (6,3), (1,1), (11,6), (15,9), (16,10), (3,2), (9,5)]⟩,
  ⟨(167/18), [(5,2), (13,7), (10,5), (14,8), (2,1), (8,4), (15,9), (4,2), (11,6), (6,3), (16,10), (1,1), (17,11), (12,7), (9,5), (18,12), (19,13), (21,15), (20,14), (3,2), (7,4)]⟩,
  ⟨(85/9), [(10,5), (14,8), (15,9), (2,1), (8,4), (11,6), (16,10), (4,2), (6,3), (17,11), (18,12), (21,15), (12,7), (19,13), (20,14), (1,1), (9,5), (3,2), (13,8), (7,4), (5,3)]⟩,
  ⟨(148/15), [(14,8), (15,9), (8,4), (2,1), (11,6), (16,10), (6,3), (4,2), (17,11), (21,15), (18,12), (20,14), (19,13), (12,7), (9,5), (1,1), (13,8), (7,4), (3,2), (5,3), (10,6)]⟩,
  ⟨(185/18), [(16,10), (11,6), (8,4), (17,11), (21,15), (18,12), (20,14), (19,13), (2,1), (6,3), (4,2), (12,7), (9,5), (13,8), (1,1), (7,4), (14,9), (3,2), (10,6), (5,3), (15,10)]⟩,
  ⟨(94/9), [(8,4), (2,1), (12,7), (6,3), (4,2), (9,5), (13,8), (14,9), (1,1), (7,4), (10,6), (15,10), (3,2), (5,3), (16,11), (21,16), (17,12), (20,15), (11,7), (18,13), (19,14)]⟩,
  ⟨(463/42), [(12,7), (6,3), (2,1), (4,2), (9,5), (13,8), (14,9), (7,4), (1,1), (10,6), (15,10), (21,16), (16,11), (5,3), (3,2), (20,15), (17,12), (19,14), (18,13), (11,7), (8,5)]⟩,
  ⟨(205/18), [(13,8), (6,3), (9,5), (2,1), (4,2), (14,9), (21,16), (15,10), (20,15), (16,11), (10,6), (19,14), (17,12), (18,13), (7,4), (1,1), (5,3), (11,7), (3,2), (8,5), (12,8)]⟩,
  ⟨(505/42), [(14,9), (20,15), (15,10), (4,2), (2,1), (19,14), (16,11), (18,13), (17,12), (10,6), (7,4), (11,7), (5,3), (1,1), (3,2), (8,5), (12,8), (13,9), (6,4), (21,17), (9,6)]⟩,
  ⟨(112/9), [(4,2), (10,6), (2,1), (7,4), (11,7), (12,8), (5,3), (8,5), (21,17), (1,1), (3,2), (13,9), (20,16), (14,10), (19,15), (15,11), (9,6), (18,14), (16,12), (17,13), (6,4)]⟩,
  ⟨(547/42), [(2,1), (7,4), (11,7), (21,17), (12,8), (5,3), (20,16), (8,5), (13,9), (19,15), (14,10), (3,2), (1,1), (18,14), (15,11), (17,13), (16,12), (9,6), (6,4), (10,7), (4,3)]⟩,
  ⟨(40/3), [(2,1), (12,8), (19,15), (13,9), (18,14), (14,10), (8,5), (17,13), (15,11), (16,12), (5,3), (3,2), (9,6), (1,1), (6,4), (10,7), (21,18), (11,8), (4,3), (7,5), (20,17)]⟩
]
private theorem gap29Paths2_checked :
    ramseyCellCheck 29 (1/2) (17/3) (40/3) (⟨0, by decide⟩ : Fin 22) (151/18)
      gap29Paths2 = true := by decide +kernel

private def gap29Paths3 : List (RamseyCell 22) := [
  ⟨(407/30), [(2,1), (13,9), (18,14), (14,10), (17,13), (15,11), (16,12), (8,5), (5,3), (9,6), (3,2), (1,1), (6,4), (10,7), (21,18), (11,8), (20,17), (4,3), (7,5), (12,9), (19,16)]⟩,
  ⟨(761/54), [(8,5), (5,3), (9,6), (21,18), (3,2), (1,1), (10,7), (6,4), (20,17), (11,8), (19,16), (12,9), (4,3), (7,5), (18,15), (13,10), (17,14), (14,11), (2,2), (16,13), (15,12)]⟩,
  ⟨(43/3), [(21,18), (5,3), (9,6), (20,17), (10,7), (3,2), (6,4), (19,16), (1,1), (11,8), (18,15), (12,9), (17,14), (13,10), (7,5), (16,13), (14,11), (15,12), (4,3), (2,2), (8,6)]⟩,
  ⟨(437/30), [(5,3), (9,6), (20,17), (10,7), (3,2), (19,16), (6,4), (11,8), (1,1), (18,15), (12,9), (17,14), (13,10), (16,13), (14,11), (7,5), (15,12), (4,3), (8,6), (2,2), (21,19)]⟩,
  ⟨(1165/78), [(20,17), (5,3), (9,6), (19,16), (10,7), (3,2), (18,15), (6,4), (11,8), (17,14), (12,9), (1,1), (16,13), (13,10), (15,12), (14,11), (7,5), (4,3), (21,19), (8,6), (2,2)]⟩,
  ⟨(1189/78), [(18,15), (10,7), (17,14), (11,8), (6,4), (3,2), (16,13), (12,9), (15,12), (13,10), (14,11), (1,1), (21,19), (7,5), (4,3), (20,18), (8,6), (2,2), (19,17), (9,7), (5,4)]⟩,
  ⟨(647/42), [(11,8), (16,13), (12,9), (15,12), (13,10), (14,11), (6,4), (3,2), (21,19), (7,5), (1,1), (20,18), (4,3), (8,6), (19,17), (9,7), (18,16), (2,2), (5,4), (10,8), (17,15)]⟩,
  ⟨(467/30), [(11,8), (16,13), (12,9), (15,12), (13,10), (14,11), (6,4), (21,19), (3,2), (7,5), (20,18), (1,1), (4,3), (8,6), (19,17), (9,7), (18,16), (2,2), (5,4), (10,8), (17,15)]⟩,
  ⟨(1243/78), [(12,9), (14,11), (13,10), (6,4), (3,2), (20,18), (7,5), (1,1), (19,17), (4,3), (8,6), (18,16), (9,7), (17,15), (2,2), (10,8), (5,4), (16,14), (11,9), (15,13), (21,20)]⟩,
  ⟨(1267/78), [(20,18), (6,4), (3,2), (19,17), (7,5), (1,1), (18,16), (8,6), (4,3), (17,15), (9,7), (16,14), (10,8), (21,20), (5,4), (2,2), (15,13), (11,9), (14,12), (12,10), (13,11)]⟩,
  ⟨(689/42), [(19,17), (3,2), (7,5), (18,16), (8,6), (1,1), (17,15), (4,3), (9,7), (21,20), (16,14), (10,8), (15,13), (11,9), (14,12), (5,4), (12,10), (13,11), (2,2), (20,19), (6,5)]⟩,
  ⟨(497/30), [(3,2), (7,5), (18,16), (8,6), (17,15), (1,1), (4,3), (21,20), (9,7), (16,14), (10,8), (15,13), (11,9), (14,12), (12,10), (13,11), (5,4), (20,19), (2,2), (6,5), (19,18)]⟩
]
private theorem gap29Paths3_checked :
    ramseyCellCheck 29 (1/2) (17/3) (497/30) (⟨0, by decide⟩ : Fin 22) (40/3)
      gap29Paths3 = true := by decide +kernel

private def gap29Paths4 : List (RamseyCell 22) := [
  ⟨(1321/78), [(18,16), (3,2), (7,5), (17,15), (8,6), (21,20), (16,14), (1,1), (4,3), (9,7), (15,13), (10,8), (14,12), (11,9), (13,11), (20,19), (12,10), (5,4), (2,2), (19,18), (6,5)]⟩,
  ⟨(311/18), [(17,15), (7,5), (21,20), (3,2), (16,14), (8,6), (15,13), (9,7), (20,19), (4,3), (1,1), (14,12), (10,8), (13,11), (11,9), (12,10), (19,18), (5,4), (2,2), (18,17), (6,5)]⟩,
  ⟨(731/42), [(21,20), (7,5), (3,2), (16,14), (8,6), (15,13), (9,7), (20,19), (14,12), (4,3), (10,8), (1,1), (13,11), (11,9), (12,10), (19,18), (5,4), (2,2), (18,17), (6,5), (17,16)]⟩,
  ⟨(421/24), [(3,2), (8,6), (20,19), (15,13), (9,7), (14,12), (10,8), (13,11), (11,9), (12,10), (4,3), (19,18), (1,1), (5,4), (18,17), (2,2), (6,5), (21,21), (17,16), (7,6), (16,15)]⟩,
  ⟨(1399/78), [(3,2), (8,6), (14,12), (9,7), (13,11), (10,8), (12,10), (19,18), (11,9), (4,3), (1,1), (18,17), (5,4), (21,21), (17,16), (2,2), (6,5), (16,15), (7,6), (20,20), (15,14)]⟩,
  ⟨(1189/66), [(3,2), (14,12), (9,7), (13,11), (19,18), (10,8), (12,10), (11,9), (4,3), (18,17), (1,1), (5,4), (21,21), (17,16), (6,5), (2,2), (16,15), (20,20), (7,6), (15,14), (8,7)]⟩,
  ⟨(773/42), [(10,8), (11,9), (18,17), (4,3), (21,21), (17,16), (1,1), (5,4), (16,15), (20,20), (6,5), (2,2), (15,14), (7,6), (14,13), (19,19), (8,7), (13,12), (9,8), (3,3), (12,11)]⟩,
  ⟨(1891/102), [(18,17), (21,21), (4,3), (17,16), (1,1), (5,4), (20,20), (16,15), (6,5), (2,2), (15,14), (7,6), (14,13), (19,19), (8,7), (13,12), (9,8), (3,3), (12,11), (10,9), (11,10)]⟩,
  ⟨(1477/78), [(17,16), (4,3), (20,20), (16,15), (5,4), (1,1), (15,14), (19,19), (6,5), (14,13), (7,6), (2,2), (13,12), (8,7), (12,11), (18,18), (9,8), (11,10), (21,22), (10,9), (3,3)]⟩,
  ⟨(1255/66), [(4,3), (20,20), (16,15), (5,4), (1,1), (15,14), (19,19), (6,5), (14,13), (7,6), (2,2), (13,12), (8,7), (12,11), (18,18), (9,8), (11,10), (21,22), (10,9), (3,3), (17,17)]⟩,
  ⟨(815/42), [(4,3), (15,14), (19,19), (5,4), (1,1), (14,13), (6,5), (13,12), (21,22), (18,18), (7,6), (12,11), (8,7), (2,2), (11,10), (9,8), (10,9), (17,17), (3,3), (20,21), (16,16)]⟩,
  ⟨(1993/102), [(4,3), (19,19), (15,14), (5,4), (1,1), (14,13), (6,5), (21,22), (13,12), (18,18), (7,6), (12,11), (8,7), (2,2), (11,10), (9,8), (10,9), (17,17), (20,21), (3,3), (16,16)]⟩
]
private theorem gap29Paths4_checked :
    ramseyCellCheck 29 (1/2) (17/3) (1993/102) (⟨0, by decide⟩ : Fin 22) (497/30)
      gap29Paths4 = true := by decide +kernel

private def gap29Paths5 : List (RamseyCell 22) := [
  ⟨(59/3), [(4,3), (14,13), (5,4), (21,22), (18,18), (1,1), (13,12), (6,5), (12,11), (7,6), (11,10), (8,7), (10,9), (9,8), (17,17), (2,2), (20,21), (16,16), (3,3), (19,20), (15,15)]⟩,
  ⟨(1321/66), [(14,13), (18,18), (5,4), (13,12), (6,5), (12,11), (1,1), (7,6), (17,17), (11,10), (20,21), (8,7), (10,9), (9,8), (2,2), (16,16), (19,20), (3,3), (15,15), (4,4), (21,23)]⟩,
  ⟨(857/42), [(13,12), (5,4), (12,11), (6,5), (17,17), (20,21), (11,10), (1,1), (7,6), (10,9), (8,7), (9,8), (16,16), (2,2), (19,20), (15,15), (3,3), (21,23), (14,14), (18,19), (4,4)]⟩,
  ⟨(2095/102), [(17,17), (5,4), (12,11), (6,5), (11,10), (7,6), (10,9), (8,7), (9,8), (1,1), (16,16), (19,20), (2,2), (15,15), (21,23), (18,19), (3,3), (14,14), (4,4), (13,13), (20,22)]⟩,
  ⟨(62/3), [(12,11), (5,4), (11,10), (6,5), (10,9), (7,6), (9,8), (8,7), (16,16), (1,1), (19,20), (15,15), (2,2), (21,23), (18,19), (14,14), (3,3), (13,13), (4,4), (20,22), (17,18)]⟩,
  ⟨(1387/66), [(6,5), (16,16), (10,9), (19,20), (7,6), (9,8), (8,7), (1,1), (21,23), (15,15), (18,19), (2,2), (14,14), (3,3), (20,22), (13,13), (17,18), (4,4), (12,12), (5,5), (11,11)]⟩,
  ⟨(899/42), [(6,5), (9,8), (7,6), (8,7), (21,23), (15,15), (1,1), (18,19), (14,14), (2,2), (20,22), (13,13), (17,18), (3,3), (12,12), (4,4), (11,11), (5,5), (16,17), (19,21), (10,10)]⟩,
  ⟨(2197/102), [(15,15), (18,19), (1,1), (14,14), (20,22), (17,18), (2,2), (13,13), (3,3), (12,12), (19,21), (16,17), (4,4), (11,11), (5,5), (21,24), (10,10), (6,6), (9,9), (7,7), (8,8)]⟩,
  ⟨(65/3), [(18,19), (14,14), (1,1), (20,22), (17,18), (13,13), (2,2), (12,12), (3,3), (19,21), (16,17), (11,11), (4,4), (21,24), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (15,16)]⟩,
  ⟨(1453/66), [(20,22), (14,14), (17,18), (1,1), (13,13), (2,2), (19,21), (12,12), (16,17), (3,3), (21,24), (11,11), (4,4), (10,10), (5,5), (9,9), (15,16), (6,6), (18,20), (8,8), (7,7)]⟩,
  ⟨(941/42), [(17,18), (13,13), (1,1), (19,21), (12,12), (21,24), (16,17), (2,2), (11,11), (3,3), (10,10), (4,4), (15,16), (18,20), (9,9), (5,5), (8,8), (6,6), (7,7), (20,23), (14,15)]⟩,
  ⟨(2299/102), [(13,13), (19,21), (21,24), (1,1), (16,17), (12,12), (2,2), (11,11), (3,3), (18,20), (15,16), (10,10), (4,4), (9,9), (20,23), (5,5), (8,8), (6,6), (7,7), (14,15), (17,19)]⟩
]
private theorem gap29Paths5_checked :
    ramseyCellCheck 29 (1/2) (17/3) (2299/102) (⟨0, by decide⟩ : Fin 22) (1993/102)
      gap29Paths5 = true := by decide +kernel

private def gap29Paths6 : List (RamseyCell 22) := [
  ⟨(68/3), [(19,21), (21,24), (16,17), (12,12), (1,1), (11,11), (2,2), (18,20), (15,16), (10,10), (3,3), (20,23), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (14,15), (17,19), (13,14)]⟩,
  ⟨(2887/126), [(16,17), (12,12), (1,1), (11,11), (18,20), (2,2), (15,16), (10,10), (20,23), (3,3), (9,9), (4,4), (8,8), (5,5), (14,15), (7,7), (6,6), (17,19), (19,22), (13,14), (21,25)]⟩,
  ⟨(845/36), [(18,20), (11,11), (20,23), (15,16), (1,1), (10,10), (2,2), (9,9), (3,3), (14,15), (17,19), (8,8), (4,4), (7,7), (5,5), (6,6), (19,22), (21,25), (13,14), (16,18), (12,13)]⟩,
  ⟨(71/3), [(10,10), (1,1), (17,19), (14,15), (9,9), (2,2), (21,25), (19,22), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (13,14), (16,18), (12,13), (18,21), (20,24), (15,17), (11,12)]⟩,
  ⟨(1585/66), [(10,10), (17,19), (14,15), (1,1), (21,25), (19,22), (9,9), (2,2), (8,8), (3,3), (7,7), (13,14), (4,4), (6,6), (5,5), (16,18), (18,21), (12,13), (20,24), (15,17), (11,12)]⟩,
  ⟨(737/30), [(9,9), (16,18), (1,1), (13,14), (8,8), (2,2), (7,7), (18,21), (20,24), (3,3), (6,6), (4,4), (5,5), (12,13), (15,17), (11,12), (17,20), (21,26), (19,23), (14,16), (10,11)]⟩,
  ⟨(151/6), [(20,24), (18,21), (8,8), (1,1), (7,7), (2,2), (6,6), (12,13), (3,3), (5,5), (4,4), (15,17), (21,26), (17,20), (11,12), (19,23), (14,16), (10,11), (9,10), (16,19), (13,15)]⟩,
  ⟨(77/3), [(7,7), (1,1), (17,20), (19,23), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (14,16), (10,11), (16,19), (20,25), (18,22), (13,15), (9,10), (8,9), (15,18), (21,27), (12,14)]⟩,
  ⟨(2035/78), [(6,6), (1,1), (5,5), (2,2), (11,12), (4,4), (3,3), (14,16), (20,25), (16,19), (10,11), (18,22), (13,15), (9,10), (21,27), (8,9), (15,18), (12,14), (19,24), (17,21), (7,8)]⟩,
  ⟨(239/9), [(5,5), (16,19), (18,22), (1,1), (4,4), (2,2), (3,3), (10,11), (13,15), (21,27), (9,10), (15,18), (19,24), (17,21), (12,14), (8,9), (7,8), (14,17), (11,13), (20,26), (6,7)]⟩,
  ⟨(1777/66), [(4,4), (1,1), (3,3), (2,2), (10,11), (21,27), (13,15), (19,24), (9,10), (15,18), (17,21), (12,14), (8,9), (7,8), (20,26), (14,17), (11,13), (6,7), (18,23), (16,20), (5,6)]⟩,
  ⟨(1307/48), [(3,3), (1,1), (2,2), (19,24), (15,18), (17,21), (9,10), (12,14), (8,9), (20,26), (14,17), (7,8), (18,23), (11,13), (16,20), (6,7), (21,28), (5,6), (10,12), (13,16), (4,5)]⟩
]
private theorem gap29Paths6_checked :
    ramseyCellCheck 29 (1/2) (17/3) (1307/48) (⟨0, by decide⟩ : Fin 22) (2299/102)
      gap29Paths6 = true := by decide +kernel

private def gap29Paths7 : List (RamseyCell 22) := [
  ⟨(83/3), [(2,2), (1,1), (9,10), (20,26), (12,14), (8,9), (18,23), (14,17), (16,20), (21,28), (11,13), (7,8), (6,7), (19,25), (13,16), (10,12), (5,6), (17,22), (15,19), (4,5), (3,4)]⟩,
  ⟨(421/15), [(2,2), (1,1), (12,14), (18,23), (14,17), (8,9), (16,20), (21,28), (11,13), (7,8), (19,25), (6,7), (13,16), (10,12), (17,22), (15,19), (5,6), (4,5), (3,4), (20,27), (9,11)]⟩,
  ⟨(2563/90), [(1,1), (14,17), (16,20), (8,9), (11,13), (19,25), (7,8), (13,16), (17,22), (15,19), (6,7), (10,12), (20,27), (5,6), (4,5), (12,15), (9,11), (18,24), (3,4), (21,29), (2,3)]⟩,
  ⟨(86/3), [(8,9), (19,25), (11,13), (7,8), (17,22), (13,16), (15,19), (20,27), (10,12), (6,7), (5,6), (18,24), (12,15), (21,29), (9,11), (4,5), (16,21), (14,18), (3,4), (2,3), (1,2)]⟩,
  ⟨29, [(11,13), (17,22), (13,16), (7,8), (15,19), (20,27), (10,12), (6,7), (18,24), (21,29), (5,6), (12,15), (9,11), (16,21), (14,18), (4,5), (3,4), (2,3), (19,26), (8,10), (1,2)]⟩
]
private theorem gap29Paths7_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) (1307/48)
      gap29Paths7 = true := by decide +kernel

private def gap29Join0 := gap29Paths0 ++ gap29Paths1
private theorem gap29Join0_checked :
    ramseyCellCheck 29 (1/2) (17/3) (151/18) (⟨0, by decide⟩ : Fin 22) 0
      gap29Join0 = true := ramseyCellCheck_append gap29Paths0_checked gap29Paths1_checked

private def gap29Join1 := gap29Paths2 ++ gap29Paths3
private theorem gap29Join1_checked :
    ramseyCellCheck 29 (1/2) (17/3) (497/30) (⟨0, by decide⟩ : Fin 22) (151/18)
      gap29Join1 = true := ramseyCellCheck_append gap29Paths2_checked gap29Paths3_checked

private def gap29Join2 := gap29Paths4 ++ gap29Paths5
private theorem gap29Join2_checked :
    ramseyCellCheck 29 (1/2) (17/3) (2299/102) (⟨0, by decide⟩ : Fin 22) (497/30)
      gap29Join2 = true := ramseyCellCheck_append gap29Paths4_checked gap29Paths5_checked

private def gap29Join3 := gap29Paths6 ++ gap29Paths7
private theorem gap29Join3_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) (2299/102)
      gap29Join3 = true := ramseyCellCheck_append gap29Paths6_checked gap29Paths7_checked

private def gap29Join4 := gap29Join0 ++ gap29Join1
private theorem gap29Join4_checked :
    ramseyCellCheck 29 (1/2) (17/3) (497/30) (⟨0, by decide⟩ : Fin 22) 0
      gap29Join4 = true := ramseyCellCheck_append gap29Join0_checked gap29Join1_checked

private def gap29Join5 := gap29Join2 ++ gap29Join3
private theorem gap29Join5_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) (497/30)
      gap29Join5 = true := ramseyCellCheck_append gap29Join2_checked gap29Join3_checked

private def gap29Join6 := gap29Join4 ++ gap29Join5
private theorem gap29Join6_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) 0
      gap29Join6 = true := ramseyCellCheck_append gap29Join4_checked gap29Join5_checked

private theorem gap29 : ramseyMaxGap 29 22 (1/2) ≤ (17/3) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl gap29Join6_checked
  have h := ramseyBound_of_numericCover 29 (1/2) (17/3) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem exactGap29 : ramseyMaxGap 29 22 (1/2) = (17/3) := by
  refine le_antisymm gap29 ?_
  apply ramsey22Witness (p := 29) (q := (1/2)) (beta := (71/3))
    (left := (46/3)) (right := 21) <;> try norm_num
  intro k
  fin_cases k
  · exact ⟨0, by norm_num [ramseyLiftValue]⟩
  · exact ⟨1, by norm_num [ramseyLiftValue]⟩
  · exact ⟨2, by norm_num [ramseyLiftValue]⟩
  · exact ⟨3, by norm_num [ramseyLiftValue]⟩
  · exact ⟨4, by norm_num [ramseyLiftValue]⟩
  · exact ⟨5, by norm_num [ramseyLiftValue]⟩
  · exact ⟨6, by norm_num [ramseyLiftValue]⟩
  · exact ⟨7, by norm_num [ramseyLiftValue]⟩
  · exact ⟨8, by norm_num [ramseyLiftValue]⟩
  · exact ⟨9, by norm_num [ramseyLiftValue]⟩
  · exact ⟨10, by norm_num [ramseyLiftValue]⟩
  · exact ⟨12, by norm_num [ramseyLiftValue]⟩
  · exact ⟨13, by norm_num [ramseyLiftValue]⟩
  · exact ⟨14, by norm_num [ramseyLiftValue]⟩
  · exact ⟨15, by norm_num [ramseyLiftValue]⟩
  · exact ⟨17, by norm_num [ramseyLiftValue]⟩
  · exact ⟨18, by norm_num [ramseyLiftValue]⟩
  · exact ⟨19, by norm_num [ramseyLiftValue]⟩
  · exact ⟨21, by norm_num [ramseyLiftValue]⟩
  · exact ⟨22, by norm_num [ramseyLiftValue]⟩
  · exact ⟨24, by norm_num [ramseyLiftValue]⟩
  · exact ⟨25, by norm_num [ramseyLiftValue]⟩

private def ramseyMidpoint0Paths0 : List (RamseyCell 22) := [
  ⟨(2847/6400), [(9,1), (13,2), (16,3), (8,1), (18,4), (12,2), (7,1), (15,3), (20,5), (6,1), (11,2), (5,1), (17,4), (14,3), (4,1), (10,2), (3,1), (19,5), (2,1), (1,1), (21,6)]⟩,
  ⟨(7511/6400), [(18,4), (8,1), (12,2), (20,5), (15,3), (7,1), (11,2), (17,4), (6,1), (14,3), (19,5), (5,1), (21,6), (10,2), (4,1), (16,4), (3,1), (13,3), (2,1), (9,2), (1,1)]⟩,
  ⟨(487/256), [(17,4), (7,1), (11,2), (19,5), (21,6), (14,3), (6,1), (10,2), (16,4), (5,1), (13,3), (18,5), (4,1), (20,6), (9,2), (3,1), (15,4), (2,1), (12,3), (1,1), (8,2)]⟩,
  ⟨(16839/6400), [(7,1), (16,4), (6,1), (10,2), (18,5), (20,6), (13,3), (5,1), (9,2), (15,4), (4,1), (12,3), (17,5), (3,1), (21,7), (19,6), (8,2), (2,1), (14,4), (1,1), (11,3)]⟩,
  ⟨(21503/6400), [(6,1), (15,4), (21,7), (5,1), (17,5), (9,2), (19,6), (12,3), (4,1), (8,2), (14,4), (3,1), (11,3), (16,5), (2,1), (20,7), (18,6), (7,2), (1,1), (13,4), (10,3)]⟩,
  ⟨(26167/6400), [(12,3), (9,2), (5,1), (14,4), (4,1), (20,7), (8,2), (16,5), (18,6), (11,3), (3,1), (7,2), (13,4), (2,1), (10,3), (21,8), (15,5), (1,1), (19,7), (17,6), (6,2)]⟩,
  ⟨(30831/6400), [(18,6), (5,1), (16,5), (11,3), (8,2), (4,1), (21,8), (13,4), (3,1), (19,7), (7,2), (15,5), (17,6), (10,3), (2,1), (6,2), (12,4), (1,1), (9,3), (20,8), (14,5)]⟩,
  ⟨(69551/12800), [(8,2), (19,7), (13,4), (4,1), (17,6), (15,5), (10,3), (7,2), (3,1), (20,8), (12,4), (2,1), (18,7), (6,2), (14,5), (16,6), (9,3), (1,1), (21,9), (5,2), (11,4)]⟩,
  ⟨(1145/192), [(4,1), (10,3), (20,8), (7,2), (12,4), (18,7), (3,1), (14,5), (16,6), (9,3), (21,9), (6,2), (2,1), (11,4), (19,8), (1,1), (5,2), (13,5), (17,7), (8,3), (15,6)]⟩,
  ⟨(114209/17600), [(10,3), (18,7), (4,1), (7,2), (12,4), (16,6), (21,9), (14,5), (3,1), (9,3), (19,8), (6,2), (2,1), (11,4), (17,7), (13,5), (15,6), (5,2), (8,3), (20,9), (1,1)]⟩,
  ⟨(11279/1600), [(4,1), (7,2), (19,8), (9,3), (3,1), (17,7), (6,2), (11,4), (15,6), (13,5), (20,9), (2,1), (8,3), (5,2), (18,8), (1,1), (10,4), (21,10), (16,7), (12,5), (14,6)]⟩,
  ⟨(19507/2560), [(17,7), (9,3), (20,9), (15,6), (3,1), (11,4), (6,2), (13,5), (18,8), (2,1), (21,10), (8,3), (5,2), (16,7), (10,4), (1,1), (14,6), (12,5), (19,9), (7,3), (4,2)]⟩
]
private theorem ramseyMidpoint0Paths0_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (19507/2560) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Paths0 = true := by decide +kernel

private def ramseyMidpoint0Paths1 : List (RamseyCell 22) := [
  ⟨(161839/20800), [(9,3), (15,6), (11,4), (13,5), (3,1), (6,2), (18,8), (21,10), (8,3), (2,1), (16,7), (5,2), (10,4), (14,6), (19,9), (12,5), (1,1), (7,3), (4,2), (17,8), (20,10)]⟩,
  ⟨(106863/12800), [(13,5), (11,4), (21,10), (18,8), (6,2), (3,1), (16,7), (8,3), (19,9), (14,6), (2,1), (10,4), (5,2), (12,5), (17,8), (1,1), (20,10), (7,3), (4,2), (15,7), (9,4)]⟩,
  ⟨(176997/20800), [(6,2), (3,1), (16,7), (8,3), (19,9), (14,6), (10,4), (12,5), (2,1), (5,2), (17,8), (20,10), (7,3), (1,1), (15,7), (4,2), (9,4), (13,6), (11,5), (21,11), (18,9)]⟩,
  ⟨(116191/12800), [(19,9), (6,2), (3,1), (14,6), (8,3), (12,5), (10,4), (20,10), (17,8), (5,2), (2,1), (15,7), (21,11), (7,3), (18,9), (13,6), (1,1), (9,4), (4,2), (11,5), (16,8)]⟩,
  ⟨(38431/4160), [(3,1), (20,10), (8,3), (12,5), (17,8), (10,4), (21,11), (5,2), (15,7), (2,1), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (4,2), (16,8), (19,10), (6,3), (14,7)]⟩,
  ⟨(6297/640), [(3,1), (21,11), (15,7), (18,9), (5,2), (13,6), (2,1), (7,3), (11,5), (9,4), (19,10), (16,8), (4,2), (1,1), (14,7), (20,11), (6,3), (17,9), (12,6), (8,4), (10,5)]⟩,
  ⟨(207313/20800), [(3,1), (15,7), (18,9), (5,2), (13,6), (2,1), (19,10), (7,3), (11,5), (16,8), (9,4), (20,11), (4,2), (14,7), (1,1), (17,9), (6,3), (12,6), (21,12), (8,4), (10,5)]⟩,
  ⟨(33817/3200), [(13,6), (19,10), (5,2), (16,8), (11,5), (7,3), (2,1), (9,4), (20,11), (14,7), (17,9), (4,2), (1,1), (21,12), (12,6), (6,3), (10,5), (8,4), (18,10), (15,8), (3,2)]⟩,
  ⟨(51893/4800), [(11,5), (5,2), (20,11), (9,4), (7,3), (14,7), (2,1), (17,9), (21,12), (12,6), (4,2), (18,10), (10,5), (6,3), (15,8), (1,1), (8,4), (19,11), (13,7), (3,2), (16,9)]⟩,
  ⟨(18279/1600), [(5,2), (17,9), (9,4), (14,7), (7,3), (2,1), (18,10), (12,6), (15,8), (4,2), (10,5), (19,11), (6,3), (8,4), (1,1), (13,7), (16,9), (20,12), (3,2), (11,6), (21,13)]⟩,
  ⟨(38481/3200), [(7,3), (18,10), (12,6), (2,1), (15,8), (19,11), (10,5), (4,2), (8,4), (6,3), (16,9), (13,7), (1,1), (20,12), (21,13), (11,6), (3,2), (17,10), (14,8), (9,5), (5,3)]⟩,
  ⟨(20261/1600), [(19,11), (20,12), (10,5), (2,1), (16,9), (13,7), (8,4), (4,2), (21,13), (6,3), (17,10), (11,6), (1,1), (14,8), (18,11), (9,5), (3,2), (7,4), (5,3), (15,9), (12,7)]⟩
]
private theorem ramseyMidpoint0Paths1_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (20261/1600) (⟨0, by decide⟩ : Fin 22) (19507/2560)
      ramseyMidpoint0Paths1 = true := by decide +kernel

private def ramseyMidpoint0Paths2 : List (RamseyCell 22) := [
  ⟨(62387/4800), [(13,7), (8,4), (2,1), (17,10), (6,3), (4,2), (11,6), (14,8), (18,11), (9,5), (1,1), (19,12), (15,9), (7,4), (3,2), (12,7), (5,3), (20,13), (16,10), (21,14), (10,6)]⟩,
  ⟨(371543/27200), [(8,4), (2,1), (18,11), (6,3), (14,8), (4,2), (11,6), (19,12), (15,9), (9,5), (20,13), (12,7), (1,1), (7,4), (21,14), (3,2), (5,3), (16,10), (10,6), (13,8), (17,11)]⟩,
  ⟨(69127/4800), [(6,3), (20,13), (2,1), (4,2), (15,9), (21,14), (9,5), (12,7), (16,10), (7,4), (1,1), (17,11), (5,3), (13,8), (3,2), (10,6), (18,12), (14,9), (8,5), (19,13), (11,7)]⟩,
  ⟨(2905/192), [(12,7), (4,2), (2,1), (9,5), (17,11), (13,8), (7,4), (18,12), (10,6), (5,3), (19,13), (1,1), (3,2), (14,9), (20,14), (8,5), (21,15), (11,7), (15,10), (6,4), (16,11)]⟩,
  ⟨(76123/4800), [(2,1), (13,8), (19,13), (7,4), (20,14), (10,6), (21,15), (14,9), (5,3), (15,10), (11,7), (3,2), (1,1), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (4,3), (18,13)]⟩,
  ⟨(90131/5440), [(7,4), (15,10), (11,7), (5,3), (16,11), (8,5), (3,2), (17,12), (1,1), (12,8), (18,13), (6,4), (9,6), (19,14), (13,9), (20,15), (21,16), (4,3), (14,10), (2,2), (10,7)]⟩,
  ⟨(221791/12800), [(11,7), (17,12), (5,3), (8,5), (18,13), (12,8), (19,14), (20,15), (21,16), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (4,3), (15,11), (7,5), (2,2), (16,12)]⟩,
  ⟨(28909/1600), [(8,5), (5,3), (13,9), (9,6), (3,2), (14,10), (6,4), (1,1), (15,11), (10,7), (16,12), (4,3), (7,5), (17,13), (11,8), (18,14), (19,15), (20,16), (2,2), (21,17), (12,9)]⟩,
  ⟨(1203/64), [(14,10), (9,6), (15,11), (3,2), (6,4), (16,12), (10,7), (17,13), (18,14), (19,15), (1,1), (21,17), (20,16), (11,8), (7,5), (4,3), (12,9), (8,6), (2,2), (13,10), (5,4)]⟩,
  ⟨(31241/1600), [(20,16), (19,15), (10,7), (6,4), (3,2), (11,8), (7,5), (1,1), (12,9), (4,3), (13,10), (8,6), (14,11), (2,2), (5,4), (15,12), (9,7), (16,13), (17,14), (21,18), (18,15)]⟩,
  ⟨(32529/1600), [(3,2), (12,9), (7,5), (13,10), (14,11), (21,18), (1,1), (4,3), (15,12), (8,6), (20,17), (16,13), (19,16), (17,14), (18,15), (9,7), (5,4), (2,2), (10,8), (6,5), (11,9)]⟩,
  ⟨(6739/320), [(3,2), (14,11), (7,5), (19,16), (15,12), (18,15), (16,13), (17,14), (8,6), (4,3), (1,1), (9,7), (5,4), (10,8), (2,2), (11,9), (6,5), (12,10), (21,19), (13,11), (20,18)]⟩
]
private theorem ramseyMidpoint0Paths2_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (6739/320) (⟨0, by decide⟩ : Fin 22) (20261/1600)
      ramseyMidpoint0Paths2 = true := by decide +kernel

private def ramseyMidpoint0Paths3 : List (RamseyCell 22) := [
  ⟨(34861/1600), [(8,6), (4,3), (9,7), (1,1), (10,8), (5,4), (21,19), (11,9), (20,18), (12,10), (2,2), (6,5), (19,17), (13,11), (18,16), (14,12), (17,15), (15,13), (16,14), (7,6), (3,3)]⟩,
  ⟨(121811/5440), [(9,7), (21,19), (4,3), (10,8), (20,18), (11,9), (19,17), (1,1), (5,4), (12,10), (18,16), (13,11), (17,15), (14,12), (16,14), (15,13), (6,5), (2,2), (7,6), (3,3), (8,7)]⟩,
  ⟨(478639/20800), [(19,17), (10,8), (4,3), (18,16), (11,9), (17,15), (12,10), (16,14), (13,11), (1,1), (15,13), (14,12), (5,4), (6,5), (2,2), (7,6), (21,20), (8,7), (3,3), (20,19), (9,8)]⟩,
  ⟨(37861/1600), [(4,3), (5,4), (1,1), (21,20), (6,5), (20,19), (7,6), (2,2), (19,18), (8,7), (18,17), (9,8), (3,3), (17,16), (10,9), (16,15), (11,10), (15,14), (12,11), (14,13), (13,12)]⟩,
  ⟨(269509/11200), [(5,4), (20,19), (6,5), (19,18), (1,1), (7,6), (18,17), (8,7), (17,16), (2,2), (9,8), (16,15), (10,9), (15,14), (11,10), (14,13), (12,11), (13,12), (3,3), (4,4), (21,21)]⟩,
  ⟨(132371/5440), [(5,4), (19,18), (6,5), (1,1), (18,17), (7,6), (17,16), (8,7), (2,2), (16,15), (9,8), (15,14), (10,9), (14,13), (11,10), (13,12), (12,11), (3,3), (21,21), (4,4), (20,20)]⟩,
  ⟨(118429/4800), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (15,14), (9,8), (2,2), (14,13), (10,9), (13,12), (11,10), (12,11), (21,21), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(681677/27200), [(6,5), (16,15), (7,6), (15,14), (1,1), (8,7), (14,13), (21,21), (9,8), (13,12), (10,9), (12,11), (11,10), (2,2), (20,20), (3,3), (19,19), (4,4), (18,18), (5,5), (17,17)]⟩,
  ⟨(121927/4800), [(6,5), (15,14), (7,6), (21,21), (14,13), (8,7), (1,1), (13,12), (9,8), (12,11), (10,9), (11,10), (20,20), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5), (16,16)]⟩,
  ⟨(701499/27200), [(7,6), (13,12), (8,7), (20,20), (12,11), (9,8), (11,10), (10,9), (1,1), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (5,5), (21,22), (15,15), (6,6), (14,14)]⟩,
  ⟨(5017/192), [(7,6), (12,11), (8,7), (11,10), (9,8), (10,9), (19,19), (1,1), (18,18), (2,2), (17,17), (3,3), (16,16), (4,4), (21,22), (15,15), (5,5), (14,14), (6,6), (20,21), (13,13)]⟩,
  ⟨(721321/27200), [(18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (4,4), (20,21), (14,14), (5,5), (13,13), (6,6), (12,12), (7,7), (11,11), (8,8), (19,20), (10,10), (9,9)]⟩
]
private theorem ramseyMidpoint0Paths3_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (721321/27200) (⟨0, by decide⟩ : Fin 22) (6739/320)
      ramseyMidpoint0Paths3 = true := by decide +kernel

private def ramseyMidpoint0Paths4 : List (RamseyCell 22) := [
  ⟨(128923/4800), [(17,17), (1,1), (21,22), (16,16), (2,2), (15,15), (3,3), (20,21), (14,14), (4,4), (13,13), (5,5), (19,20), (12,12), (6,6), (11,11), (7,7), (10,10), (8,8), (9,9), (18,19)]⟩,
  ⟨(305509/11200), [(16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (11,11), (6,6), (10,10), (18,19), (7,7), (9,9), (8,8), (17,18), (21,23)]⟩,
  ⟨(310319/11200), [(15,15), (1,1), (14,14), (19,20), (2,2), (13,13), (3,3), (12,12), (18,19), (4,4), (11,11), (5,5), (10,10), (6,6), (9,9), (7,7), (8,8), (21,23), (17,18), (16,17), (20,22)]⟩,
  ⟨(318481/11200), [(13,13), (18,19), (1,1), (12,12), (21,23), (2,2), (11,11), (17,18), (3,3), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (7,7), (20,22), (16,17), (15,16), (19,21), (14,15)]⟩,
  ⟨(793943/27200), [(11,11), (20,22), (1,1), (10,10), (16,17), (2,2), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (19,21), (15,16), (14,15), (18,20), (21,24), (13,14), (12,13), (17,19)]⟩,
  ⟨(910367/30400), [(9,9), (15,16), (1,1), (8,8), (2,2), (7,7), (3,3), (6,6), (4,4), (5,5), (18,20), (21,24), (14,15), (13,14), (17,19), (20,23), (12,13), (11,12), (16,18), (10,11), (19,22)]⟩,
  ⟨(344881/11200), [(7,7), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (17,19), (20,23), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (9,10), (18,21), (8,9), (14,16)]⟩,
  ⟨(50571/1600), [(5,5), (1,1), (4,4), (2,2), (3,3), (16,18), (19,22), (12,13), (11,12), (21,25), (15,17), (18,21), (10,11), (9,10), (14,16), (20,24), (8,9), (17,20), (7,8), (13,15), (6,7)]⟩,
  ⟨(412751/12800), [(3,3), (1,1), (2,2), (15,17), (18,21), (11,12), (10,11), (20,24), (14,16), (17,20), (9,10), (8,9), (13,15), (19,23), (7,8), (16,19), (6,7), (12,14), (21,26), (5,6), (4,5)]⟩,
  ⟨(422079/12800), [(1,1), (14,16), (17,20), (10,11), (9,10), (19,23), (13,15), (16,19), (21,26), (8,9), (7,8), (12,14), (18,22), (6,7), (15,18), (5,6), (11,13), (20,25), (4,5), (3,4), (2,3)]⟩,
  ⟨33, [(9,10), (19,23), (13,15), (16,19), (21,26), (8,9), (12,14), (7,8), (18,22), (15,18), (6,7), (11,13), (20,25), (5,6), (4,5), (3,4), (14,17), (17,21), (2,3), (10,12), (1,2)]⟩
]
private theorem ramseyMidpoint0Paths4_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (721321/27200)
      ramseyMidpoint0Paths4 = true := by decide +kernel

private def ramseyMidpoint0Join0 := ramseyMidpoint0Paths0 ++ ramseyMidpoint0Paths1
private theorem ramseyMidpoint0Join0_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (20261/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Join0 = true := ramseyCellCheck_append ramseyMidpoint0Paths0_checked ramseyMidpoint0Paths1_checked

private def ramseyMidpoint0Join1 := ramseyMidpoint0Paths2 ++ ramseyMidpoint0Paths3
private theorem ramseyMidpoint0Join1_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (721321/27200) (⟨0, by decide⟩ : Fin 22) (20261/1600)
      ramseyMidpoint0Join1 = true := ramseyCellCheck_append ramseyMidpoint0Paths2_checked ramseyMidpoint0Paths3_checked

private def ramseyMidpoint0Join2 := ramseyMidpoint0Join0 ++ ramseyMidpoint0Join1
private theorem ramseyMidpoint0Join2_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (721321/27200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Join2 = true := ramseyCellCheck_append ramseyMidpoint0Join0_checked ramseyMidpoint0Join1_checked

private def ramseyMidpoint0Join3 := ramseyMidpoint0Join2 ++ ramseyMidpoint0Paths4
private theorem ramseyMidpoint0Join3_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Join3 = true := ramseyCellCheck_append ramseyMidpoint0Join2_checked ramseyMidpoint0Paths4_checked

private theorem ramseyMidpoint0 : ramseyMaxGap 33 22 (583/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint0Join3_checked
  have h := ramseyBound_of_numericCover 33 (583/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab0 :
    ∀ u ∈ Set.Icc ((9/25) : ℝ) (59/160), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (9/25) (59/160)
  convert ramseyMidpoint0 using 1 <;> norm_num

private def ramseyMidpoint1Paths0 : List (RamseyCell 22) := [
  ⟨(15141/30400), [(13,2), (16,3), (9,1), (8,1), (18,4), (12,2), (15,3), (20,5), (7,1), (6,1), (11,2), (17,4), (5,1), (14,3), (4,1), (10,2), (19,5), (3,1), (21,6), (2,1), (1,1)]⟩,
  ⟨(13839/12800), [(12,2), (15,3), (8,1), (7,1), (17,4), (11,2), (14,3), (19,5), (6,1), (21,6), (5,1), (10,2), (16,4), (4,1), (13,3), (3,1), (9,2), (18,5), (2,1), (1,1), (20,6)]⟩,
  ⟨(2211/1280), [(17,4), (19,5), (7,1), (21,6), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (13,3), (18,5), (4,1), (20,6), (9,2), (3,1), (15,4), (2,1), (12,3), (1,1), (8,2)]⟩,
  ⟨(11821/4800), [(7,1), (16,4), (18,5), (6,1), (20,6), (10,2), (13,3), (5,1), (15,4), (9,2), (4,1), (12,3), (17,5), (21,7), (3,1), (19,6), (8,2), (2,1), (14,4), (1,1), (11,3)]⟩,
  ⟨(20607/6400), [(6,1), (15,4), (21,7), (17,5), (19,6), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (3,1), (11,3), (16,5), (20,7), (18,6), (2,1), (7,2), (1,1), (13,4), (10,3)]⟩,
  ⟨(25383/6400), [(12,3), (9,2), (5,1), (14,4), (20,7), (16,5), (18,6), (4,1), (8,2), (11,3), (3,1), (13,4), (7,2), (21,8), (2,1), (10,3), (15,5), (19,7), (17,6), (1,1), (6,2)]⟩,
  ⟨(30159/6400), [(5,1), (11,3), (21,8), (8,2), (4,1), (13,4), (19,7), (15,5), (17,6), (3,1), (7,2), (10,3), (2,1), (12,4), (6,2), (20,8), (1,1), (9,3), (14,5), (18,7), (16,6)]⟩,
  ⟨(687/128), [(8,2), (13,4), (17,6), (15,5), (4,1), (10,3), (7,2), (20,8), (3,1), (12,4), (18,7), (14,5), (2,1), (16,6), (6,2), (9,3), (21,9), (1,1), (11,4), (5,2), (19,8)]⟩,
  ⟨(76191/12800), [(20,8), (4,1), (10,3), (18,7), (7,2), (12,4), (16,6), (14,5), (21,9), (3,1), (9,3), (6,2), (2,1), (19,8), (11,4), (17,7), (1,1), (13,5), (5,2), (15,6), (8,3)]⟩,
  ⟨(111591/17600), [(18,7), (10,3), (4,1), (21,9), (7,2), (16,6), (12,4), (14,5), (3,1), (19,8), (9,3), (6,2), (2,1), (17,7), (11,4), (15,6), (13,5), (5,2), (20,9), (8,3), (1,1)]⟩,
  ⟨(10887/1600), [(4,1), (7,2), (19,8), (9,3), (3,1), (17,7), (6,2), (11,4), (15,6), (20,9), (13,5), (2,1), (8,3), (5,2), (18,8), (21,10), (1,1), (10,4), (16,7), (12,5), (14,6)]⟩,
  ⟨(23761/3200), [(17,7), (9,3), (20,9), (15,6), (3,1), (11,4), (6,2), (13,5), (18,8), (2,1), (21,10), (8,3), (5,2), (16,7), (10,4), (1,1), (14,6), (12,5), (19,9), (7,3), (4,2)]⟩
]
private theorem ramseyMidpoint1Paths0_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (23761/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Paths0 = true := by decide +kernel

private def ramseyMidpoint1Paths1 : List (RamseyCell 22) := [
  ⟨(12081/1600), [(9,3), (15,6), (11,4), (13,5), (3,1), (6,2), (21,10), (18,8), (8,3), (16,7), (2,1), (5,2), (10,4), (14,6), (19,9), (12,5), (1,1), (7,3), (17,8), (4,2), (20,10)]⟩,
  ⟨(137859/17600), [(9,3), (13,5), (11,4), (21,10), (18,8), (3,1), (6,2), (16,7), (8,3), (2,1), (19,9), (14,6), (10,4), (5,2), (12,5), (1,1), (17,8), (7,3), (20,10), (4,2), (15,7)]⟩,
  ⟨(172083/20800), [(6,2), (3,1), (16,7), (19,9), (8,3), (14,6), (10,4), (12,5), (2,1), (5,2), (17,8), (20,10), (7,3), (1,1), (15,7), (4,2), (9,4), (21,11), (13,6), (11,5), (18,9)]⟩,
  ⟨(531/64), [(6,2), (16,7), (3,1), (19,9), (8,3), (14,6), (10,4), (12,5), (2,1), (5,2), (20,10), (17,8), (7,3), (15,7), (1,1), (21,11), (4,2), (9,4), (13,6), (18,9), (11,5)]⟩,
  ⟨(150993/17600), [(16,7), (6,2), (19,9), (3,1), (14,6), (8,3), (12,5), (10,4), (20,10), (2,1), (17,8), (5,2), (15,7), (7,3), (21,11), (1,1), (18,9), (4,2), (13,6), (9,4), (11,5)]⟩,
  ⟨(37521/4160), [(14,6), (3,1), (8,3), (20,10), (12,5), (17,8), (10,4), (5,2), (2,1), (21,11), (15,7), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (4,2), (16,8), (19,10), (6,3)]⟩,
  ⟨(14469/1600), [(20,10), (3,1), (8,3), (12,5), (17,8), (10,4), (21,11), (5,2), (15,7), (2,1), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (4,2), (19,10), (16,8), (6,3), (14,7)]⟩,
  ⟨(30123/3200), [(17,8), (3,1), (12,5), (8,3), (10,4), (21,11), (15,7), (5,2), (18,9), (2,1), (13,6), (7,3), (11,5), (9,4), (19,10), (1,1), (16,8), (4,2), (14,7), (6,3), (20,11)]⟩,
  ⟨(203127/20800), [(3,1), (15,7), (18,9), (5,2), (13,6), (2,1), (7,3), (19,10), (11,5), (16,8), (9,4), (4,2), (1,1), (20,11), (14,7), (17,9), (6,3), (12,6), (21,12), (8,4), (10,5)]⟩,
  ⟨(15663/1600), [(3,1), (18,9), (15,7), (5,2), (13,6), (19,10), (2,1), (7,3), (11,5), (16,8), (9,4), (20,11), (4,2), (14,7), (1,1), (17,9), (6,3), (21,12), (12,6), (8,4), (10,5)]⟩,
  ⟨(131247/12800), [(3,1), (13,6), (5,2), (19,10), (16,8), (2,1), (11,5), (7,3), (9,4), (20,11), (14,7), (4,2), (17,9), (1,1), (21,12), (12,6), (6,3), (10,5), (8,4), (18,10), (15,8)]⟩,
  ⟨(16857/1600), [(16,8), (20,11), (5,2), (11,5), (7,3), (9,4), (17,9), (2,1), (21,12), (14,7), (4,2), (12,6), (18,10), (1,1), (15,8), (6,3), (10,5), (8,4), (19,11), (3,2), (13,7)]⟩
]
private theorem ramseyMidpoint1Paths1_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (16857/1600) (⟨0, by decide⟩ : Fin 22) (23761/3200)
      ramseyMidpoint1Paths1 = true := by decide +kernel

private def ramseyMidpoint1Paths2 : List (RamseyCell 22) := [
  ⟨(35701/3200), [(20,11), (11,5), (5,2), (9,4), (7,3), (21,12), (17,9), (14,7), (2,1), (12,6), (18,10), (4,2), (15,8), (10,5), (6,3), (1,1), (8,4), (19,11), (13,7), (16,9), (3,2)]⟩,
  ⟨(314697/27200), [(5,2), (9,4), (14,7), (7,3), (18,10), (2,1), (12,6), (15,8), (4,2), (19,11), (10,5), (6,3), (8,4), (1,1), (16,9), (13,7), (20,12), (21,13), (3,2), (11,6), (17,10)]⟩,
  ⟨(326901/27200), [(12,6), (15,8), (19,11), (2,1), (10,5), (20,12), (16,9), (4,2), (8,4), (13,7), (6,3), (21,13), (17,10), (1,1), (11,6), (14,8), (3,2), (9,5), (18,11), (5,3), (7,4)]⟩,
  ⟨(40477/3200), [(20,12), (10,5), (2,1), (16,9), (21,13), (13,7), (8,4), (4,2), (6,3), (17,10), (11,6), (1,1), (14,8), (18,11), (9,5), (3,2), (7,4), (5,3), (19,12), (15,9), (12,7)]⟩,
  ⟨(21447/1600), [(13,7), (17,10), (8,4), (2,1), (6,3), (4,2), (18,11), (14,8), (11,6), (19,12), (9,5), (1,1), (15,9), (20,13), (12,7), (7,4), (3,2), (5,3), (21,14), (16,10), (10,6)]⟩,
  ⟨(22641/1600), [(14,8), (19,12), (11,6), (6,3), (2,1), (4,2), (20,13), (15,9), (21,14), (9,5), (12,7), (16,10), (7,4), (1,1), (5,3), (3,2), (17,11), (13,8), (10,6), (18,12), (8,5)]⟩,
  ⟨(71999/4800), [(12,7), (4,2), (2,1), (9,5), (17,11), (13,8), (7,4), (18,12), (10,6), (19,13), (5,3), (1,1), (3,2), (14,9), (20,14), (21,15), (8,5), (11,7), (15,10), (6,4), (16,11)]⟩,
  ⟨(75581/4800), [(2,1), (13,8), (19,13), (20,14), (7,4), (10,6), (21,15), (14,9), (5,3), (15,10), (3,2), (11,7), (1,1), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (18,13), (4,3)]⟩,
  ⟨(88941/5440), [(10,6), (7,4), (15,10), (5,3), (11,7), (16,11), (8,5), (3,2), (17,12), (1,1), (12,8), (18,13), (6,4), (19,14), (9,6), (20,15), (13,9), (21,16), (4,3), (2,2), (14,10)]⟩,
  ⟨(27407/1600), [(11,7), (17,12), (5,3), (18,13), (8,5), (12,8), (19,14), (20,15), (21,16), (3,2), (1,1), (13,9), (9,6), (6,4), (14,10), (4,3), (10,7), (15,11), (7,5), (2,2), (16,12)]⟩,
  ⟨(543141/30400), [(12,8), (8,5), (5,3), (13,9), (3,2), (9,6), (14,10), (6,4), (1,1), (15,11), (10,7), (16,12), (4,3), (17,13), (7,5), (18,14), (11,8), (19,15), (20,16), (21,17), (2,2)]⟩,
  ⟨(29763/1600), [(14,10), (9,6), (15,11), (3,2), (16,12), (6,4), (10,7), (17,13), (18,14), (21,17), (19,15), (1,1), (20,16), (11,8), (7,5), (4,3), (12,9), (2,2), (8,6), (13,10), (5,4)]⟩
]
private theorem ramseyMidpoint1Paths2_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (29763/1600) (⟨0, by decide⟩ : Fin 22) (16857/1600)
      ramseyMidpoint1Paths2 = true := by decide +kernel

private def ramseyMidpoint1Paths3 : List (RamseyCell 22) := [
  ⟨(30957/1600), [(19,15), (10,7), (6,4), (3,2), (11,8), (1,1), (7,5), (12,9), (4,3), (13,10), (8,6), (14,11), (2,2), (15,12), (5,4), (9,7), (16,13), (21,18), (17,14), (20,17), (18,15)]⟩,
  ⟨(32151/1600), [(3,2), (12,9), (7,5), (13,10), (14,11), (21,18), (1,1), (4,3), (15,12), (20,17), (8,6), (16,13), (19,16), (17,14), (18,15), (9,7), (5,4), (2,2), (10,8), (6,5), (11,9)]⟩,
  ⟨(6669/320), [(3,2), (14,11), (19,16), (7,5), (15,12), (18,15), (16,13), (17,14), (8,6), (4,3), (1,1), (9,7), (5,4), (10,8), (2,2), (11,9), (6,5), (12,10), (21,19), (13,11), (20,18)]⟩,
  ⟨(34539/1600), [(8,6), (4,3), (9,7), (1,1), (10,8), (5,4), (21,19), (11,9), (2,2), (20,18), (12,10), (6,5), (19,17), (13,11), (18,16), (14,12), (17,15), (15,13), (16,14), (7,6), (3,3)]⟩,
  ⟨(389253/17600), [(8,6), (9,7), (4,3), (21,19), (10,8), (1,1), (20,18), (11,9), (5,4), (19,17), (12,10), (18,16), (13,11), (17,15), (14,12), (2,2), (16,14), (15,13), (6,5), (7,6), (3,3)]⟩,
  ⟨(473361/20800), [(10,8), (18,16), (4,3), (11,9), (17,15), (12,10), (16,14), (13,11), (15,13), (14,12), (1,1), (5,4), (6,5), (2,2), (7,6), (21,20), (8,7), (20,19), (3,3), (9,8), (19,18)]⟩,
  ⟨(36927/1600), [(17,15), (4,3), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (5,4), (1,1), (6,5), (2,2), (21,20), (7,6), (20,19), (8,7), (3,3), (19,18), (9,8), (18,17), (10,9)]⟩,
  ⟨(488883/20800), [(4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (7,6), (2,2), (19,18), (8,7), (18,17), (9,8), (3,3), (17,16), (10,9), (16,15), (11,10), (15,14), (12,11), (14,13), (13,12)]⟩,
  ⟨(724227/30400), [(5,4), (20,19), (1,1), (6,5), (19,18), (7,6), (18,17), (2,2), (8,7), (17,16), (9,8), (16,15), (10,9), (15,14), (3,3), (11,10), (14,13), (12,11), (13,12), (4,4), (21,21)]⟩,
  ⟨(131181/5440), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (14,13), (11,10), (3,3), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(313791/12800), [(5,4), (18,17), (6,5), (17,16), (1,1), (7,6), (16,15), (8,7), (15,14), (9,8), (14,13), (2,2), (10,9), (13,12), (11,10), (21,21), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(676203/27200), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (14,13), (9,8), (21,21), (13,12), (10,9), (2,2), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩
]
private theorem ramseyMidpoint1Paths3_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (676203/27200) (⟨0, by decide⟩ : Fin 22) (29763/1600)
      ramseyMidpoint1Paths3 = true := by decide +kernel

private def ramseyMidpoint1Paths4 : List (RamseyCell 22) := [
  ⟨(323343/12800), [(6,5), (21,21), (15,14), (7,6), (14,13), (8,7), (13,12), (1,1), (9,8), (12,11), (10,9), (20,20), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5), (16,16)]⟩,
  ⟨(696501/27200), [(6,5), (14,13), (7,6), (13,12), (8,7), (20,20), (12,11), (9,8), (1,1), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (5,5), (21,22), (15,15)]⟩,
  ⟨(66579/2560), [(8,7), (11,10), (9,8), (19,19), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14), (6,6), (13,13), (7,7), (12,12)]⟩,
  ⟨(716799/27200), [(9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (4,4), (20,21), (14,14), (5,5), (13,13), (6,6), (12,12), (7,7), (19,20), (11,11), (8,8), (10,10)]⟩,
  ⟨(42897/1600), [(17,17), (21,22), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (4,4), (19,20), (13,13), (5,5), (12,12), (6,6), (11,11), (7,7), (10,10), (8,8), (18,19), (9,9)]⟩,
  ⟨(737097/27200), [(21,22), (16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (11,11), (6,6), (10,10), (7,7), (18,19), (9,9), (8,8), (17,18)]⟩,
  ⟨(88203/3200), [(15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (12,12), (18,19), (4,4), (11,11), (5,5), (10,10), (6,6), (9,9), (21,23), (7,7), (8,8), (17,18), (16,17), (20,22)]⟩,
  ⟨(116403/4160), [(14,14), (1,1), (13,13), (18,19), (2,2), (12,12), (3,3), (11,11), (21,23), (4,4), (17,18), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (16,17), (20,22), (15,16), (19,21)]⟩,
  ⟨(18219/640), [(13,13), (21,23), (1,1), (12,12), (17,18), (2,2), (11,11), (3,3), (10,10), (4,4), (9,9), (20,22), (5,5), (8,8), (16,17), (6,6), (7,7), (15,16), (19,21), (14,15), (18,20)]⟩,
  ⟨(93277/3200), [(17,18), (11,11), (1,1), (20,22), (10,10), (2,2), (16,17), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (19,21), (15,16), (14,15), (18,20), (21,24), (13,14), (12,13)]⟩,
  ⟨(48033/1600), [(15,16), (9,9), (1,1), (8,8), (2,2), (7,7), (21,24), (18,20), (3,3), (6,6), (4,4), (5,5), (14,15), (13,14), (17,19), (20,23), (12,13), (16,18), (11,12), (19,22), (10,11)]⟩,
  ⟨(49299/1600), [(7,7), (1,1), (6,6), (20,23), (17,19), (2,2), (5,5), (3,3), (4,4), (13,14), (12,13), (16,18), (19,22), (11,12), (15,17), (10,11), (21,25), (18,21), (9,10), (14,16), (8,9)]⟩
]
private theorem ramseyMidpoint1Paths4_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (49299/1600) (⟨0, by decide⟩ : Fin 22) (676203/27200)
      ramseyMidpoint1Paths4 = true := by decide +kernel

private def ramseyMidpoint1Paths5 : List (RamseyCell 22) := [
  ⟨(10047/320), [(5,5), (1,1), (4,4), (2,2), (3,3), (16,18), (19,22), (12,13), (11,12), (21,25), (15,17), (18,21), (10,11), (9,10), (14,16), (20,24), (8,9), (17,20), (7,8), (13,15), (6,7)]⟩,
  ⟨(51429/1600), [(3,3), (1,1), (2,2), (18,21), (15,17), (11,12), (10,11), (20,24), (14,16), (17,20), (9,10), (8,9), (13,15), (19,23), (7,8), (16,19), (6,7), (21,26), (12,14), (5,6), (4,5)]⟩,
  ⟨(52623/1600), [(1,1), (17,20), (14,16), (10,11), (9,10), (19,23), (13,15), (21,26), (16,19), (8,9), (7,8), (12,14), (18,22), (6,7), (15,18), (5,6), (20,25), (11,13), (4,5), (3,4), (2,3)]⟩,
  ⟨33, [(1,1), (10,11), (19,23), (9,10), (13,15), (21,26), (16,19), (8,9), (12,14), (7,8), (18,22), (15,18), (6,7), (20,25), (11,13), (5,6), (4,5), (3,4), (17,21), (14,17), (2,3)]⟩
]
private theorem ramseyMidpoint1Paths5_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (49299/1600)
      ramseyMidpoint1Paths5 = true := by decide +kernel

private def ramseyMidpoint1Join0 := ramseyMidpoint1Paths0 ++ ramseyMidpoint1Paths1
private theorem ramseyMidpoint1Join0_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (16857/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Join0 = true := ramseyCellCheck_append ramseyMidpoint1Paths0_checked ramseyMidpoint1Paths1_checked

private def ramseyMidpoint1Join1 := ramseyMidpoint1Paths2 ++ ramseyMidpoint1Paths3
private theorem ramseyMidpoint1Join1_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (676203/27200) (⟨0, by decide⟩ : Fin 22) (16857/1600)
      ramseyMidpoint1Join1 = true := ramseyCellCheck_append ramseyMidpoint1Paths2_checked ramseyMidpoint1Paths3_checked

private def ramseyMidpoint1Join2 := ramseyMidpoint1Paths4 ++ ramseyMidpoint1Paths5
private theorem ramseyMidpoint1Join2_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (676203/27200)
      ramseyMidpoint1Join2 = true := ramseyCellCheck_append ramseyMidpoint1Paths4_checked ramseyMidpoint1Paths5_checked

private def ramseyMidpoint1Join3 := ramseyMidpoint1Join0 ++ ramseyMidpoint1Join1
private theorem ramseyMidpoint1Join3_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (676203/27200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Join3 = true := ramseyCellCheck_append ramseyMidpoint1Join0_checked ramseyMidpoint1Join1_checked

private def ramseyMidpoint1Join4 := ramseyMidpoint1Join3 ++ ramseyMidpoint1Join2
private theorem ramseyMidpoint1Join4_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Join4 = true := ramseyCellCheck_append ramseyMidpoint1Join3_checked ramseyMidpoint1Join2_checked

private theorem ramseyMidpoint1 : ramseyMaxGap 33 22 (597/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint1Join4_checked
  have h := ramseyBound_of_numericCover 33 (597/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab1 :
    ∀ u ∈ Set.Icc ((59/160) : ℝ) (151/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (59/160) (151/400)
  convert ramseyMidpoint1 using 1 <;> norm_num

private def ramseyMidpoint2Paths0 : List (RamseyCell 22) := [
  ⟨(2573/3200), [(9,1), (18,4), (8,1), (20,5), (12,2), (15,3), (7,1), (11,2), (6,1), (17,4), (14,3), (5,1), (19,5), (21,6), (10,2), (4,1), (3,1), (2,1), (16,4), (13,3), (1,1)]⟩,
  ⟨(5003/3200), [(8,1), (17,4), (7,1), (19,5), (11,2), (21,6), (14,3), (6,1), (10,2), (5,1), (16,4), (13,3), (4,1), (18,5), (20,6), (9,2), (3,1), (2,1), (1,1), (15,4), (12,3)]⟩,
  ⟨(6107/2560), [(7,1), (16,4), (18,5), (20,6), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (4,1), (12,3), (17,5), (21,7), (19,6), (3,1), (8,2), (2,1), (14,4), (1,1), (11,3)]⟩,
  ⟨(8051/2560), [(6,1), (15,4), (21,7), (17,5), (19,6), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (3,1), (11,3), (16,5), (20,7), (18,6), (2,1), (7,2), (1,1), (13,4), (10,3)]⟩,
  ⟨(1999/512), [(12,3), (9,2), (5,1), (14,4), (20,7), (16,5), (18,6), (4,1), (8,2), (11,3), (3,1), (13,4), (21,8), (7,2), (2,1), (10,3), (15,5), (19,7), (17,6), (1,1), (6,2)]⟩,
  ⟨(11939/2560), [(5,1), (11,3), (21,8), (8,2), (4,1), (13,4), (19,7), (15,5), (17,6), (3,1), (7,2), (10,3), (2,1), (12,4), (20,8), (6,2), (1,1), (9,3), (14,5), (18,7), (16,6)]⟩,
  ⟨(33503/6400), [(19,7), (8,2), (13,4), (17,6), (15,5), (4,1), (10,3), (7,2), (3,1), (20,8), (12,4), (18,7), (2,1), (14,5), (16,6), (6,2), (9,3), (21,9), (1,1), (5,2), (11,4)]⟩,
  ⟨(38363/6400), [(4,1), (10,3), (18,7), (7,2), (12,4), (16,6), (21,9), (14,5), (3,1), (9,3), (6,2), (2,1), (19,8), (11,4), (17,7), (1,1), (13,5), (15,6), (5,2), (8,3), (20,9)]⟩,
  ⟨(6727/1024), [(12,4), (4,1), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (11,4), (15,6), (13,5), (20,9), (2,1), (8,3), (5,2), (1,1), (18,8), (21,10), (10,4), (16,7)]⟩,
  ⟨(21263/3200), [(4,1), (7,2), (19,8), (9,3), (3,1), (17,7), (6,2), (11,4), (15,6), (20,9), (13,5), (2,1), (8,3), (5,2), (18,8), (21,10), (1,1), (10,4), (16,7), (12,5), (14,6)]⟩,
  ⟨(49351/7040), [(4,1), (7,2), (17,7), (9,3), (3,1), (20,9), (6,2), (15,6), (11,4), (13,5), (2,1), (18,8), (8,3), (21,10), (5,2), (1,1), (16,7), (10,4), (14,6), (12,5), (19,9)]⟩,
  ⟨(23693/3200), [(9,3), (15,6), (11,4), (13,5), (3,1), (6,2), (21,10), (18,8), (8,3), (2,1), (16,7), (5,2), (10,4), (14,6), (19,9), (12,5), (1,1), (7,3), (4,2), (17,8), (20,10)]⟩
]
private theorem ramseyMidpoint2Paths0_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (23693/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Paths0 = true := by decide +kernel

private def ramseyMidpoint2Paths1 : List (RamseyCell 22) := [
  ⟨(54697/7040), [(9,3), (13,5), (11,4), (21,10), (18,8), (3,1), (6,2), (16,7), (8,3), (2,1), (19,9), (14,6), (10,4), (5,2), (12,5), (1,1), (17,8), (7,3), (20,10), (4,2), (15,7)]⟩,
  ⟨(26123/3200), [(6,2), (3,1), (16,7), (19,9), (8,3), (14,6), (10,4), (12,5), (2,1), (5,2), (20,10), (17,8), (7,3), (1,1), (15,7), (4,2), (21,11), (9,4), (13,6), (18,9), (11,5)]⟩,
  ⟨(60043/7040), [(16,7), (6,2), (19,9), (3,1), (14,6), (8,3), (12,5), (10,4), (20,10), (2,1), (17,8), (5,2), (15,7), (7,3), (21,11), (1,1), (18,9), (4,2), (13,6), (9,4), (11,5)]⟩,
  ⟨(28553/3200), [(14,6), (3,1), (20,10), (8,3), (12,5), (17,8), (10,4), (21,11), (5,2), (2,1), (15,7), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (4,2), (19,10), (16,8), (6,3)]⟩,
  ⟨(90841/9600), [(12,5), (8,3), (3,1), (10,4), (21,11), (15,7), (18,9), (5,2), (2,1), (13,6), (7,3), (11,5), (9,4), (19,10), (16,8), (1,1), (4,2), (14,7), (20,11), (6,3), (17,9)]⟩,
  ⟨(30983/3200), [(3,1), (18,9), (15,7), (5,2), (13,6), (2,1), (19,10), (7,3), (11,5), (16,8), (9,4), (20,11), (4,2), (1,1), (14,7), (17,9), (6,3), (21,12), (12,6), (8,4), (10,5)]⟩,
  ⟨(98131/9600), [(3,1), (13,6), (19,10), (5,2), (16,8), (11,5), (7,3), (2,1), (9,4), (20,11), (14,7), (17,9), (4,2), (1,1), (21,12), (12,6), (6,3), (10,5), (8,4), (18,10), (15,8)]⟩,
  ⟨(33413/3200), [(13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (9,4), (2,1), (17,9), (21,12), (14,7), (4,2), (12,6), (18,10), (1,1), (6,3), (10,5), (15,8), (8,4), (19,11), (3,2)]⟩,
  ⟨(49541/4480), [(20,11), (11,5), (5,2), (9,4), (7,3), (21,12), (17,9), (14,7), (2,1), (12,6), (18,10), (4,2), (15,8), (10,5), (6,3), (1,1), (8,4), (19,11), (13,7), (16,9), (3,2)]⟩,
  ⟨(58643/5120), [(5,2), (9,4), (14,7), (7,3), (18,10), (2,1), (12,6), (15,8), (4,2), (19,11), (10,5), (6,3), (8,4), (1,1), (16,9), (20,12), (13,7), (21,13), (3,2), (11,6), (17,10)]⟩,
  ⟨(25883/2176), [(12,6), (15,8), (19,11), (2,1), (20,12), (10,5), (16,9), (4,2), (8,4), (13,7), (6,3), (21,13), (17,10), (1,1), (11,6), (14,8), (3,2), (9,5), (18,11), (5,3), (7,4)]⟩,
  ⟨(30443/2432), [(20,12), (16,9), (10,5), (21,13), (2,1), (13,7), (8,4), (4,2), (6,3), (17,10), (11,6), (14,8), (1,1), (18,11), (9,5), (3,2), (19,12), (7,4), (5,3), (15,9), (12,7)]⟩
]
private theorem ramseyMidpoint2Paths1_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (30443/2432) (⟨0, by decide⟩ : Fin 22) (23693/3200)
      ramseyMidpoint2Paths1 = true := by decide +kernel

private def ramseyMidpoint2Paths2 : List (RamseyCell 22) := [
  ⟨(42383/3200), [(13,7), (17,10), (8,4), (2,1), (6,3), (4,2), (18,11), (14,8), (11,6), (19,12), (9,5), (1,1), (15,9), (20,13), (12,7), (7,4), (3,2), (5,3), (21,14), (16,10), (10,6)]⟩,
  ⟨(44813/3200), [(14,8), (19,12), (11,6), (6,3), (2,1), (4,2), (20,13), (15,9), (21,14), (9,5), (12,7), (16,10), (7,4), (1,1), (5,3), (3,2), (17,11), (13,8), (10,6), (18,12), (8,5)]⟩,
  ⟨(47243/3200), [(4,2), (2,1), (16,10), (12,7), (9,5), (17,11), (7,4), (13,8), (18,12), (10,6), (5,3), (1,1), (3,2), (19,13), (14,9), (20,14), (8,5), (11,7), (21,15), (15,10), (6,4)]⟩,
  ⟨(90133/5760), [(2,1), (13,8), (19,13), (20,14), (7,4), (10,6), (21,15), (14,9), (5,3), (15,10), (3,2), (1,1), (11,7), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (18,13), (4,3)]⟩,
  ⟨(94507/5760), [(7,4), (15,10), (11,7), (16,11), (5,3), (8,5), (17,12), (3,2), (1,1), (12,8), (18,13), (19,14), (20,15), (6,4), (9,6), (21,16), (13,9), (4,3), (14,10), (2,2), (10,7)]⟩,
  ⟨(98881/5760), [(11,7), (17,12), (18,13), (19,14), (5,3), (8,5), (20,15), (21,16), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (15,11), (4,3), (7,5), (16,12), (2,2)]⟩,
  ⟨(20651/1152), [(5,3), (13,9), (9,6), (14,10), (3,2), (6,4), (15,11), (1,1), (10,7), (16,12), (17,13), (18,14), (4,3), (7,5), (19,15), (21,17), (20,16), (11,8), (2,2), (12,9), (8,6)]⟩,
  ⟨(107629/5760), [(9,6), (15,11), (16,12), (3,2), (17,13), (6,4), (21,17), (18,14), (20,16), (19,15), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (8,6), (13,10), (2,2), (5,4), (14,11)]⟩,
  ⟨(112003/5760), [(10,7), (6,4), (3,2), (11,8), (7,5), (12,9), (1,1), (4,3), (13,10), (8,6), (14,11), (15,12), (21,18), (2,2), (16,13), (5,4), (20,17), (17,14), (19,16), (18,15), (9,7)]⟩,
  ⟨(13061/640), [(3,2), (12,9), (7,5), (13,10), (21,18), (14,11), (20,17), (15,12), (1,1), (4,3), (19,16), (16,13), (18,15), (17,14), (8,6), (9,7), (5,4), (2,2), (10,8), (6,5), (11,9)]⟩,
  ⟨(108659/5120), [(3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (5,4), (11,9), (2,2), (21,19), (12,10), (6,5), (20,18), (13,11), (19,17), (14,12), (18,16), (15,13), (17,15), (16,14)]⟩,
  ⟨(267049/12160), [(8,6), (9,7), (21,19), (4,3), (10,8), (20,18), (1,1), (11,9), (19,17), (5,4), (12,10), (18,16), (13,11), (17,15), (14,12), (16,14), (15,13), (2,2), (6,5), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint2Paths2_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (267049/12160) (⟨0, by decide⟩ : Fin 22) (30443/2432)
      ramseyMidpoint2Paths2 = true := by decide +kernel

private def ramseyMidpoint2Paths3 : List (RamseyCell 22) := [
  ⟨(2891/128), [(10,8), (18,16), (4,3), (11,9), (17,15), (12,10), (16,14), (13,11), (15,13), (14,12), (1,1), (5,4), (6,5), (2,2), (7,6), (21,20), (8,7), (20,19), (3,3), (9,8), (19,18)]⟩,
  ⟨(55787/2432), [(11,9), (16,14), (4,3), (12,10), (15,13), (13,11), (14,12), (5,4), (1,1), (6,5), (21,20), (2,2), (7,6), (20,19), (8,7), (19,18), (3,3), (9,8), (18,17), (10,9), (17,16)]⟩,
  ⟨(14941/640), [(4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (7,6), (2,2), (19,18), (8,7), (18,17), (9,8), (3,3), (17,16), (10,9), (16,15), (11,10), (15,14), (12,11), (14,13), (13,12)]⟩,
  ⟨(288169/12160), [(5,4), (20,19), (1,1), (6,5), (19,18), (7,6), (18,17), (2,2), (8,7), (17,16), (9,8), (16,15), (10,9), (15,14), (3,3), (11,10), (14,13), (12,11), (13,12), (4,4), (21,21)]⟩,
  ⟨(260731/10880), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(124787/5120), [(5,4), (18,17), (6,5), (17,16), (1,1), (7,6), (16,15), (8,7), (15,14), (9,8), (2,2), (14,13), (10,9), (13,12), (11,10), (21,21), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(268993/10880), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (14,13), (9,8), (21,21), (13,12), (10,9), (2,2), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(25735/1024), [(6,5), (21,21), (15,14), (7,6), (14,13), (8,7), (1,1), (13,12), (9,8), (12,11), (10,9), (20,20), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5), (16,16)]⟩,
  ⟨(55451/2176), [(6,5), (14,13), (7,6), (13,12), (8,7), (20,20), (12,11), (9,8), (1,1), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (5,5), (21,22), (15,15)]⟩,
  ⟨(132563/5120), [(8,7), (11,10), (19,19), (9,8), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14), (6,6), (13,13), (7,7), (12,12)]⟩,
  ⟨(285517/10880), [(8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (4,4), (20,21), (14,14), (5,5), (13,13), (6,6), (12,12), (7,7), (19,20), (11,11)]⟩,
  ⟨(170783/6400), [(17,17), (21,22), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (4,4), (19,20), (13,13), (5,5), (12,12), (6,6), (11,11), (7,7), (10,10), (8,8), (18,19), (9,9)]⟩
]
private theorem ramseyMidpoint2Paths3_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (170783/6400) (⟨0, by decide⟩ : Fin 22) (267049/12160)
      ramseyMidpoint2Paths3 = true := by decide +kernel

private def ramseyMidpoint2Paths4 : List (RamseyCell 22) := [
  ⟨(293779/10880), [(21,22), (16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (11,11), (6,6), (18,19), (10,10), (7,7), (9,9), (8,8), (17,18)]⟩,
  ⟨(175643/6400), [(15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (12,12), (18,19), (4,4), (11,11), (5,5), (10,10), (6,6), (9,9), (7,7), (21,23), (8,8), (17,18), (16,17), (20,22)]⟩,
  ⟨(17857/640), [(14,14), (1,1), (13,13), (18,19), (2,2), (12,12), (21,23), (3,3), (11,11), (17,18), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (20,22), (16,17), (15,16), (19,21)]⟩,
  ⟨(91591/3200), [(21,23), (12,12), (1,1), (17,18), (11,11), (2,2), (10,10), (3,3), (20,22), (9,9), (4,4), (16,17), (8,8), (5,5), (7,7), (6,6), (15,16), (19,21), (14,15), (18,20), (13,14)]⟩,
  ⟨(15007/512), [(10,10), (19,21), (1,1), (9,9), (2,2), (15,16), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (14,15), (18,20), (21,24), (13,14), (17,19), (12,13), (20,23), (11,12), (16,18)]⟩,
  ⟨(287461/9600), [(15,16), (9,9), (1,1), (8,8), (2,2), (7,7), (21,24), (18,20), (3,3), (6,6), (4,4), (5,5), (14,15), (13,14), (17,19), (20,23), (12,13), (16,18), (11,12), (19,22), (10,11)]⟩,
  ⟨(294751/9600), [(7,7), (1,1), (6,6), (20,23), (17,19), (2,2), (5,5), (3,3), (4,4), (13,14), (12,13), (16,18), (19,22), (11,12), (15,17), (10,11), (21,25), (18,21), (9,10), (14,16), (8,9)]⟩,
  ⟨(302041/9600), [(5,5), (19,22), (16,18), (1,1), (4,4), (2,2), (3,3), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (14,16), (9,10), (20,24), (17,20), (8,9), (13,15), (7,8), (6,7)]⟩,
  ⟨(309331/9600), [(3,3), (1,1), (2,2), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (13,15), (8,9), (19,23), (16,19), (7,8), (21,26), (12,14), (6,7), (5,6), (4,5), (18,22), (15,18)]⟩,
  ⟨33, [(1,1), (10,11), (19,23), (9,10), (13,15), (21,26), (16,19), (8,9), (12,14), (7,8), (18,22), (15,18), (6,7), (20,25), (11,13), (5,6), (4,5), (3,4), (17,21), (14,17), (2,3)]⟩
]
private theorem ramseyMidpoint2Paths4_checked :
    ramseyCellCheck 33 (243/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (170783/6400)
      ramseyMidpoint2Paths4 = true := by decide +kernel

private def ramseyMidpoint2Join0 := ramseyMidpoint2Paths0 ++ ramseyMidpoint2Paths1
private theorem ramseyMidpoint2Join0_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (30443/2432) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Join0 = true := ramseyCellCheck_append ramseyMidpoint2Paths0_checked ramseyMidpoint2Paths1_checked

private def ramseyMidpoint2Join1 := ramseyMidpoint2Paths2 ++ ramseyMidpoint2Paths3
private theorem ramseyMidpoint2Join1_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (170783/6400) (⟨0, by decide⟩ : Fin 22) (30443/2432)
      ramseyMidpoint2Join1 = true := ramseyCellCheck_append ramseyMidpoint2Paths2_checked ramseyMidpoint2Paths3_checked

private def ramseyMidpoint2Join2 := ramseyMidpoint2Join0 ++ ramseyMidpoint2Join1
private theorem ramseyMidpoint2Join2_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (170783/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Join2 = true := ramseyCellCheck_append ramseyMidpoint2Join0_checked ramseyMidpoint2Join1_checked

private def ramseyMidpoint2Join3 := ramseyMidpoint2Join2 ++ ramseyMidpoint2Paths4
private theorem ramseyMidpoint2Join3_checked :
    ramseyCellCheck 33 (243/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Join3 = true := ramseyCellCheck_append ramseyMidpoint2Join2_checked ramseyMidpoint2Paths4_checked

private theorem ramseyMidpoint2 : ramseyMaxGap 33 22 (243/640) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint2Join3_checked
  have h := ramseyBound_of_numericCover 33 (243/640) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab2 :
    ∀ u ∈ Set.Icc ((151/400) : ℝ) (611/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (151/400) (611/1600)
  convert ramseyMidpoint2 using 1 <;> norm_num

private def ramseyMidpoint3Paths0 : List (RamseyCell 22) := [
  ⟨(9863/12800), [(18,4), (20,5), (8,1), (12,2), (15,3), (7,1), (17,4), (11,2), (6,1), (14,3), (19,5), (21,6), (5,1), (10,2), (4,1), (16,4), (3,1), (13,3), (2,1), (9,2), (1,1)]⟩,
  ⟨(4907/3200), [(8,1), (17,4), (19,5), (7,1), (21,6), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (13,3), (18,5), (4,1), (20,6), (9,2), (3,1), (2,1), (15,4), (12,3), (1,1)]⟩,
  ⟨(29527/12800), [(7,1), (16,4), (18,5), (20,6), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (4,1), (12,3), (17,5), (21,7), (19,6), (3,1), (8,2), (2,1), (14,4), (1,1), (11,3)]⟩,
  ⟨(39359/12800), [(10,2), (6,1), (15,4), (21,7), (17,5), (19,6), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (3,1), (11,3), (16,5), (20,7), (18,6), (2,1), (7,2), (1,1), (13,4)]⟩,
  ⟨(49191/12800), [(12,3), (9,2), (5,1), (14,4), (20,7), (16,5), (18,6), (4,1), (8,2), (11,3), (3,1), (13,4), (21,8), (7,2), (2,1), (10,3), (15,5), (19,7), (17,6), (1,1), (6,2)]⟩,
  ⟨(59023/12800), [(5,1), (11,3), (21,8), (8,2), (4,1), (13,4), (19,7), (15,5), (17,6), (3,1), (7,2), (10,3), (2,1), (12,4), (20,8), (6,2), (1,1), (9,3), (14,5), (18,7), (16,6)]⟩,
  ⟨(32887/6400), [(11,3), (19,7), (8,2), (13,4), (17,6), (15,5), (4,1), (10,3), (7,2), (3,1), (20,8), (12,4), (18,7), (2,1), (14,5), (16,6), (6,2), (9,3), (21,9), (1,1), (5,2)]⟩,
  ⟨(37803/6400), [(4,1), (10,3), (18,7), (7,2), (12,4), (16,6), (21,9), (14,5), (3,1), (9,3), (6,2), (2,1), (19,8), (11,4), (17,7), (1,1), (13,5), (15,6), (5,2), (8,3), (20,9)]⟩,
  ⟨(165711/25600), [(12,4), (4,1), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (11,4), (15,6), (20,9), (2,1), (13,5), (8,3), (5,2), (1,1), (18,8), (21,10), (10,4), (16,7)]⟩,
  ⟨(20871/3200), [(14,5), (4,1), (7,2), (19,8), (9,3), (3,1), (17,7), (6,2), (11,4), (20,9), (15,6), (13,5), (2,1), (8,3), (5,2), (18,8), (1,1), (21,10), (10,4), (16,7), (12,5)]⟩,
  ⟨(48889/7040), [(4,1), (7,2), (17,7), (9,3), (3,1), (20,9), (6,2), (15,6), (11,4), (13,5), (2,1), (18,8), (8,3), (21,10), (5,2), (1,1), (16,7), (10,4), (14,6), (12,5), (19,9)]⟩,
  ⟨(23329/3200), [(20,9), (9,3), (15,6), (11,4), (13,5), (3,1), (6,2), (21,10), (18,8), (8,3), (2,1), (16,7), (5,2), (10,4), (19,9), (14,6), (12,5), (1,1), (7,3), (4,2), (17,8)]⟩
]
private theorem ramseyMidpoint3Paths0_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (23329/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint3Paths0 = true := by decide +kernel

private def ramseyMidpoint3Paths1 : List (RamseyCell 22) := [
  ⟨(75379/9600), [(9,3), (13,5), (21,10), (11,4), (18,8), (3,1), (6,2), (16,7), (8,3), (19,9), (2,1), (14,6), (10,4), (5,2), (12,5), (17,8), (1,1), (20,10), (7,3), (4,2), (15,7)]⟩,
  ⟨(25787/3200), [(6,2), (3,1), (16,7), (19,9), (8,3), (14,6), (10,4), (12,5), (2,1), (5,2), (20,10), (17,8), (7,3), (1,1), (15,7), (21,11), (4,2), (9,4), (18,9), (13,6), (11,5)]⟩,
  ⟨(298521/35200), [(16,7), (6,2), (19,9), (3,1), (14,6), (8,3), (12,5), (10,4), (20,10), (17,8), (2,1), (5,2), (15,7), (21,11), (7,3), (1,1), (18,9), (4,2), (13,6), (9,4), (11,5)]⟩,
  ⟨(5649/640), [(14,6), (20,10), (3,1), (8,3), (17,8), (12,5), (10,4), (21,11), (5,2), (2,1), (15,7), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (4,2), (19,10), (16,8), (6,3)]⟩,
  ⟨(90127/9600), [(17,8), (12,5), (3,1), (8,3), (10,4), (21,11), (15,7), (18,9), (5,2), (2,1), (13,6), (7,3), (11,5), (9,4), (19,10), (16,8), (1,1), (4,2), (14,7), (20,11), (6,3)]⟩,
  ⟨(30703/3200), [(10,4), (3,1), (18,9), (15,7), (5,2), (13,6), (2,1), (19,10), (7,3), (11,5), (16,8), (9,4), (4,2), (20,11), (1,1), (14,7), (17,9), (6,3), (21,12), (12,6), (8,4)]⟩,
  ⟨(64567/6400), [(3,1), (13,6), (19,10), (5,2), (16,8), (11,5), (2,1), (7,3), (9,4), (20,11), (14,7), (4,2), (17,9), (21,12), (1,1), (12,6), (6,3), (10,5), (8,4), (18,10), (15,8)]⟩,
  ⟨(33161/3200), [(13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (9,4), (2,1), (17,9), (21,12), (14,7), (4,2), (12,6), (1,1), (18,10), (6,3), (10,5), (15,8), (8,4), (19,11), (3,2)]⟩,
  ⟨(69483/6400), [(11,5), (5,2), (9,4), (21,12), (7,3), (17,9), (14,7), (2,1), (12,6), (18,10), (4,2), (15,8), (10,5), (1,1), (6,3), (8,4), (19,11), (13,7), (3,2), (16,9), (20,12)]⟩,
  ⟨(11639/1024), [(5,2), (9,4), (14,7), (7,3), (18,10), (2,1), (12,6), (15,8), (4,2), (19,11), (10,5), (6,3), (8,4), (1,1), (20,12), (16,9), (13,7), (21,13), (3,2), (11,6), (17,10)]⟩,
  ⟨(642077/54400), [(15,8), (12,6), (19,11), (2,1), (20,12), (10,5), (16,9), (4,2), (8,4), (13,7), (21,13), (6,3), (1,1), (17,10), (11,6), (14,8), (3,2), (18,11), (9,5), (5,3), (7,4)]⟩,
  ⟨(240727/19200), [(20,12), (16,9), (21,13), (10,5), (2,1), (13,7), (8,4), (4,2), (6,3), (17,10), (11,6), (14,8), (18,11), (1,1), (9,5), (3,2), (19,12), (7,4), (5,3), (15,9), (12,7)]⟩
]
private theorem ramseyMidpoint3Paths1_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (240727/19200) (⟨0, by decide⟩ : Fin 22) (23329/3200)
      ramseyMidpoint3Paths1 = true := by decide +kernel

private def ramseyMidpoint3Paths2 : List (RamseyCell 22) := [
  ⟨(725649/54400), [(8,4), (2,1), (18,11), (6,3), (14,8), (4,2), (11,6), (19,12), (15,9), (20,13), (9,5), (1,1), (12,7), (21,14), (7,4), (3,2), (16,10), (5,3), (10,6), (13,8), (17,11)]⟩,
  ⟨(404027/28800), [(11,6), (20,13), (6,3), (2,1), (4,2), (21,14), (15,9), (9,5), (12,7), (16,10), (7,4), (1,1), (17,11), (5,3), (13,8), (3,2), (10,6), (18,12), (14,9), (19,13), (8,5)]⟩,
  ⟨(426149/28800), [(16,10), (4,2), (2,1), (12,7), (9,5), (17,11), (13,8), (7,4), (18,12), (10,6), (19,13), (5,3), (1,1), (3,2), (14,9), (20,14), (21,15), (8,5), (11,7), (15,10), (6,4)]⟩,
  ⟨(448271/28800), [(2,1), (13,8), (19,13), (20,14), (7,4), (21,15), (10,6), (14,9), (5,3), (15,10), (3,2), (1,1), (11,7), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (18,13), (4,3)]⟩,
  ⟨(470393/28800), [(7,4), (15,10), (11,7), (16,11), (5,3), (8,5), (17,12), (3,2), (1,1), (12,8), (18,13), (19,14), (20,15), (6,4), (9,6), (21,16), (13,9), (4,3), (14,10), (2,2), (10,7)]⟩,
  ⟨(98503/5760), [(11,7), (17,12), (18,13), (5,3), (19,14), (8,5), (20,15), (21,16), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (4,3), (15,11), (7,5), (16,12), (2,2)]⟩,
  ⟨(514637/28800), [(8,5), (5,3), (13,9), (9,6), (3,2), (14,10), (6,4), (15,11), (1,1), (10,7), (16,12), (17,13), (4,3), (18,14), (7,5), (19,15), (21,17), (20,16), (11,8), (2,2), (12,9)]⟩,
  ⟨(536759/28800), [(9,6), (15,11), (16,12), (3,2), (17,13), (6,4), (21,17), (18,14), (20,16), (19,15), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (8,6), (2,2), (13,10), (5,4), (14,11)]⟩,
  ⟨(558881/28800), [(10,7), (6,4), (3,2), (11,8), (12,9), (7,5), (1,1), (4,3), (13,10), (14,11), (8,6), (15,12), (21,18), (16,13), (20,17), (17,14), (19,16), (18,15), (2,2), (5,4), (9,7)]⟩,
  ⟨(521839/25600), [(3,2), (12,9), (13,10), (21,18), (7,5), (14,11), (20,17), (15,12), (19,16), (16,13), (18,15), (17,14), (1,1), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9), (6,5)]⟩,
  ⟨(203101/9600), [(17,14), (16,13), (3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (5,4), (2,2), (11,9), (21,19), (12,10), (6,5), (20,18), (13,11), (19,17), (14,12), (18,16), (15,13)]⟩,
  ⟨(238421/10880), [(8,6), (9,7), (21,19), (4,3), (10,8), (1,1), (20,18), (11,9), (19,17), (5,4), (12,10), (18,16), (13,11), (17,15), (14,12), (16,14), (15,13), (2,2), (6,5), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint3Paths2_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (238421/10880) (⟨0, by decide⟩ : Fin 22) (240727/19200)
      ramseyMidpoint3Paths2 = true := by decide +kernel

private def ramseyMidpoint3Paths3 : List (RamseyCell 22) := [
  ⟨(71869/3200), [(10,8), (18,16), (4,3), (11,9), (17,15), (12,10), (16,14), (13,11), (15,13), (14,12), (1,1), (5,4), (6,5), (2,2), (7,6), (21,20), (8,7), (20,19), (3,3), (9,8), (19,18)]⟩,
  ⟨(1388557/60800), [(10,8), (17,15), (4,3), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (5,4), (1,1), (6,5), (21,20), (2,2), (7,6), (20,19), (8,7), (3,3), (19,18), (9,8), (18,17)]⟩,
  ⟨(74327/3200), [(4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (7,6), (19,18), (2,2), (8,7), (18,17), (9,8), (17,16), (3,3), (10,9), (16,15), (11,10), (15,14), (12,11), (14,13), (13,12)]⟩,
  ⟨(1435259/60800), [(5,4), (20,19), (1,1), (6,5), (19,18), (7,6), (18,17), (2,2), (8,7), (17,16), (9,8), (16,15), (10,9), (15,14), (3,3), (11,10), (14,13), (12,11), (13,12), (4,4), (21,21)]⟩,
  ⟨(259541/10880), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(621247/25600), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (15,14), (2,2), (9,8), (14,13), (10,9), (13,12), (11,10), (21,21), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(1339491/54400), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (14,13), (21,21), (9,8), (13,12), (2,2), (10,9), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(640911/25600), [(6,5), (21,21), (15,14), (7,6), (14,13), (1,1), (8,7), (13,12), (9,8), (12,11), (20,20), (10,9), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5), (16,16)]⟩,
  ⟨(1381277/54400), [(6,5), (14,13), (7,6), (13,12), (20,20), (8,7), (12,11), (9,8), (1,1), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (5,5), (21,22), (15,15)]⟩,
  ⟨(26423/1024), [(7,6), (12,11), (8,7), (11,10), (9,8), (19,19), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14), (6,6), (13,13)]⟩,
  ⟨(1423063/54400), [(8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (4,4), (20,21), (14,14), (5,5), (13,13), (6,6), (12,12), (19,20), (7,7), (11,11)]⟩,
  ⟨(170167/6400), [(17,17), (21,22), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (4,4), (19,20), (13,13), (5,5), (12,12), (6,6), (11,11), (7,7), (10,10), (8,8), (18,19), (9,9)]⟩
]
private theorem ramseyMidpoint3Paths3_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (170167/6400) (⟨0, by decide⟩ : Fin 22) (238421/10880)
      ramseyMidpoint3Paths3 = true := by decide +kernel

private def ramseyMidpoint3Paths4 : List (RamseyCell 22) := [
  ⟨(1464849/54400), [(21,22), (16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (11,11), (6,6), (18,19), (10,10), (7,7), (9,9), (8,8), (17,18)]⟩,
  ⟨(175083/6400), [(15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (12,12), (18,19), (4,4), (11,11), (5,5), (10,10), (6,6), (9,9), (21,23), (7,7), (8,8), (17,18), (16,17), (20,22)]⟩,
  ⟨(3563/128), [(14,14), (1,1), (13,13), (18,19), (2,2), (12,12), (3,3), (21,23), (11,11), (4,4), (17,18), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (20,22), (16,17), (15,16), (19,21)]⟩,
  ⟨(91129/3200), [(21,23), (12,12), (1,1), (17,18), (11,11), (2,2), (10,10), (3,3), (20,22), (9,9), (4,4), (16,17), (8,8), (5,5), (7,7), (6,6), (15,16), (19,21), (14,15), (18,20), (13,14)]⟩,
  ⟨(557527/19200), [(20,22), (11,11), (1,1), (16,17), (10,10), (2,2), (9,9), (3,3), (8,8), (4,4), (19,21), (7,7), (5,5), (6,6), (15,16), (14,15), (18,20), (21,24), (13,14), (17,19), (12,13)]⟩,
  ⟨(383103/12800), [(9,9), (1,1), (15,16), (8,8), (2,2), (7,7), (3,3), (6,6), (4,4), (5,5), (21,24), (18,20), (14,15), (13,14), (17,19), (20,23), (12,13), (11,12), (16,18), (19,22), (10,11)]⟩,
  ⟨(78587/2560), [(14,15), (7,7), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (20,23), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (18,21), (9,10), (8,9)]⟩,
  ⟨(20087/640), [(5,5), (1,1), (4,4), (2,2), (3,3), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (9,10), (14,16), (20,24), (17,20), (8,9), (7,8), (13,15), (6,7)]⟩,
  ⟨(102893/3200), [(3,3), (1,1), (2,2), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (13,15), (19,23), (8,9), (16,19), (7,8), (21,26), (12,14), (6,7), (5,6), (18,22), (4,5), (15,18)]⟩,
  ⟨(105351/3200), [(1,1), (10,11), (19,23), (9,10), (21,26), (13,15), (16,19), (8,9), (12,14), (7,8), (18,22), (15,18), (6,7), (20,25), (11,13), (5,6), (4,5), (3,4), (17,21), (14,17), (2,3)]⟩,
  ⟨33, [(9,10), (13,15), (16,19), (8,9), (18,22), (12,14), (20,25), (7,8), (15,18), (6,7), (11,13), (5,6), (17,21), (14,17), (4,5), (10,12), (3,4), (19,24), (2,3), (1,2), (21,27)]⟩
]
private theorem ramseyMidpoint3Paths4_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (170167/6400)
      ramseyMidpoint3Paths4 = true := by decide +kernel

private def ramseyMidpoint3Join0 := ramseyMidpoint3Paths0 ++ ramseyMidpoint3Paths1
private theorem ramseyMidpoint3Join0_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (240727/19200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint3Join0 = true := ramseyCellCheck_append ramseyMidpoint3Paths0_checked ramseyMidpoint3Paths1_checked

private def ramseyMidpoint3Join1 := ramseyMidpoint3Paths2 ++ ramseyMidpoint3Paths3
private theorem ramseyMidpoint3Join1_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (170167/6400) (⟨0, by decide⟩ : Fin 22) (240727/19200)
      ramseyMidpoint3Join1 = true := ramseyCellCheck_append ramseyMidpoint3Paths2_checked ramseyMidpoint3Paths3_checked

private def ramseyMidpoint3Join2 := ramseyMidpoint3Join0 ++ ramseyMidpoint3Join1
private theorem ramseyMidpoint3Join2_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (170167/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint3Join2 = true := ramseyCellCheck_append ramseyMidpoint3Join0_checked ramseyMidpoint3Join1_checked

private def ramseyMidpoint3Join3 := ramseyMidpoint3Join2 ++ ramseyMidpoint3Paths4
private theorem ramseyMidpoint3Join3_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint3Join3 = true := ramseyCellCheck_append ramseyMidpoint3Join2_checked ramseyMidpoint3Paths4_checked

private theorem ramseyMidpoint3 : ramseyMaxGap 33 22 (1229/3200) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint3Join3_checked
  have h := ramseyBound_of_numericCover 33 (1229/3200) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab3 :
    ∀ u ∈ Set.Icc ((611/1600) : ℝ) (309/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (611/1600) (309/800)
  convert ramseyMidpoint3 using 1 <;> norm_num

private def ramseyMidpoint4Paths0 : List (RamseyCell 22) := [
  ⟨(18263/25600), [(18,4), (20,5), (8,1), (12,2), (15,3), (7,1), (17,4), (11,2), (6,1), (14,3), (19,5), (21,6), (5,1), (10,2), (4,1), (3,1), (16,4), (13,3), (2,1), (1,1), (9,2)]⟩,
  ⟨(7619/5120), [(8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (13,3), (18,5), (20,6), (4,1), (9,2), (3,1), (2,1), (15,4), (12,3), (1,1)]⟩,
  ⟨(57927/25600), [(7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (4,1), (12,3), (21,7), (17,5), (19,6), (3,1), (8,2), (2,1), (1,1), (14,4), (11,3)]⟩,
  ⟨(77759/25600), [(10,2), (6,1), (21,7), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (3,1), (11,3), (20,7), (16,5), (18,6), (2,1), (7,2), (1,1), (13,4)]⟩,
  ⟨(14173/3840), [(12,3), (9,2), (5,1), (14,4), (20,7), (16,5), (18,6), (4,1), (8,2), (11,3), (3,1), (13,4), (21,8), (7,2), (2,1), (10,3), (15,5), (19,7), (1,1), (17,6), (6,2)]⟩,
  ⟨(85739/19200), [(16,5), (5,1), (11,3), (21,8), (8,2), (4,1), (13,4), (19,7), (15,5), (17,6), (3,1), (7,2), (10,3), (2,1), (12,4), (20,8), (6,2), (1,1), (9,3), (14,5), (18,7)]⟩,
  ⟨(64927/12800), [(11,3), (19,7), (8,2), (13,4), (17,6), (15,5), (4,1), (10,3), (7,2), (3,1), (20,8), (12,4), (18,7), (2,1), (14,5), (16,6), (6,2), (9,3), (21,9), (1,1), (5,2)]⟩,
  ⟨(74843/12800), [(4,1), (10,3), (18,7), (7,2), (12,4), (16,6), (21,9), (14,5), (3,1), (9,3), (6,2), (2,1), (19,8), (11,4), (17,7), (1,1), (13,5), (15,6), (5,2), (8,3), (20,9)]⟩,
  ⟨(328111/51200), [(12,4), (4,1), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (11,4), (15,6), (20,9), (2,1), (13,5), (8,3), (5,2), (1,1), (18,8), (21,10), (10,4), (16,7)]⟩,
  ⟨(41231/6400), [(4,1), (7,2), (19,8), (9,3), (3,1), (17,7), (6,2), (20,9), (11,4), (15,6), (13,5), (2,1), (8,3), (18,8), (5,2), (21,10), (1,1), (10,4), (16,7), (12,5), (14,6)]⟩,
  ⟨(8981/1280), [(7,2), (17,7), (9,3), (20,9), (3,1), (15,6), (11,4), (6,2), (13,5), (18,8), (2,1), (21,10), (8,3), (5,2), (16,7), (1,1), (10,4), (14,6), (12,5), (19,9), (4,2)]⟩,
  ⟨(46189/6400), [(9,3), (15,6), (11,4), (13,5), (3,1), (6,2), (21,10), (18,8), (8,3), (2,1), (16,7), (5,2), (19,9), (10,4), (14,6), (12,5), (1,1), (7,3), (17,8), (4,2), (20,10)]⟩
]
private theorem ramseyMidpoint4Paths0_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (46189/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint4Paths0 = true := by decide +kernel

private def ramseyMidpoint4Paths1 : List (RamseyCell 22) := [
  ⟨(49863/6400), [(9,3), (21,10), (13,5), (11,4), (18,8), (3,1), (6,2), (16,7), (8,3), (19,9), (2,1), (14,6), (10,4), (5,2), (12,5), (17,8), (1,1), (20,10), (7,3), (4,2), (15,7)]⟩,
  ⟨(51147/6400), [(6,2), (16,7), (3,1), (19,9), (8,3), (14,6), (10,4), (12,5), (2,1), (5,2), (20,10), (17,8), (7,3), (1,1), (15,7), (21,11), (4,2), (18,9), (9,4), (13,6), (11,5)]⟩,
  ⟨(595271/70400), [(16,7), (6,2), (19,9), (3,1), (14,6), (8,3), (12,5), (10,4), (20,10), (17,8), (2,1), (5,2), (15,7), (21,11), (7,3), (1,1), (18,9), (4,2), (13,6), (9,4), (11,5)]⟩,
  ⟨(11221/1280), [(14,6), (20,10), (3,1), (17,8), (8,3), (12,5), (10,4), (21,11), (5,2), (15,7), (2,1), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (4,2), (19,10), (16,8), (6,3)]⟩,
  ⟨(18935/2048), [(17,8), (3,1), (12,5), (8,3), (10,4), (21,11), (15,7), (5,2), (18,9), (2,1), (13,6), (7,3), (11,5), (9,4), (19,10), (16,8), (1,1), (4,2), (14,7), (20,11), (6,3)]⟩,
  ⟨(61063/6400), [(8,3), (10,4), (3,1), (18,9), (15,7), (5,2), (13,6), (2,1), (19,10), (7,3), (11,5), (16,8), (9,4), (4,2), (1,1), (20,11), (14,7), (17,9), (6,3), (21,12), (12,6)]⟩,
  ⟨(513039/51200), [(3,1), (13,6), (19,10), (5,2), (16,8), (2,1), (11,5), (7,3), (9,4), (20,11), (14,7), (4,2), (17,9), (1,1), (21,12), (12,6), (6,3), (10,5), (8,4), (18,10), (15,8)]⟩,
  ⟨(66021/6400), [(13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (9,4), (2,1), (17,9), (21,12), (14,7), (4,2), (12,6), (1,1), (18,10), (6,3), (10,5), (15,8), (8,4), (3,2), (19,11)]⟩,
  ⟨(552703/51200), [(20,11), (11,5), (5,2), (9,4), (7,3), (21,12), (17,9), (14,7), (2,1), (12,6), (4,2), (18,10), (15,8), (1,1), (10,5), (6,3), (8,4), (19,11), (13,7), (3,2), (16,9)]⟩,
  ⟨(23159/2048), [(5,2), (9,4), (14,7), (7,3), (18,10), (2,1), (12,6), (15,8), (4,2), (19,11), (10,5), (6,3), (8,4), (1,1), (20,12), (16,9), (13,7), (21,13), (3,2), (11,6), (17,10)]⟩,
  ⟨(75937/6400), [(15,8), (19,11), (12,6), (2,1), (20,12), (10,5), (16,9), (4,2), (8,4), (13,7), (21,13), (6,3), (1,1), (17,10), (11,6), (14,8), (3,2), (18,11), (9,5), (5,3), (7,4)]⟩,
  ⟨(79793/6400), [(20,12), (16,9), (21,13), (10,5), (2,1), (13,7), (8,4), (4,2), (6,3), (17,10), (11,6), (14,8), (18,11), (1,1), (9,5), (3,2), (19,12), (7,4), (5,3), (15,9), (12,7)]⟩
]
private theorem ramseyMidpoint4Paths1_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (79793/6400) (⟨0, by decide⟩ : Fin 22) (46189/6400)
      ramseyMidpoint4Paths1 = true := by decide +kernel

private def ramseyMidpoint4Paths2 : List (RamseyCell 22) := [
  ⟨(595331/44800), [(8,4), (2,1), (18,11), (6,3), (14,8), (4,2), (11,6), (19,12), (20,13), (15,9), (9,5), (1,1), (12,7), (21,14), (7,4), (3,2), (16,10), (5,3), (10,6), (13,8), (17,11)]⟩,
  ⟨(268159/19200), [(11,6), (20,13), (6,3), (2,1), (4,2), (21,14), (15,9), (9,5), (12,7), (16,10), (7,4), (1,1), (17,11), (5,3), (3,2), (13,8), (10,6), (18,12), (14,9), (19,13), (8,5)]⟩,
  ⟨(283033/19200), [(16,10), (4,2), (2,1), (12,7), (9,5), (17,11), (13,8), (7,4), (18,12), (10,6), (19,13), (5,3), (1,1), (3,2), (14,9), (20,14), (21,15), (8,5), (11,7), (15,10), (6,4)]⟩,
  ⟨(297907/19200), [(2,1), (13,8), (19,13), (20,14), (7,4), (21,15), (10,6), (14,9), (5,3), (15,10), (3,2), (1,1), (11,7), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (18,13), (4,3)]⟩,
  ⟨(312781/19200), [(10,6), (7,4), (15,10), (11,7), (5,3), (16,11), (8,5), (17,12), (3,2), (1,1), (12,8), (18,13), (19,14), (6,4), (20,15), (9,6), (21,16), (13,9), (4,3), (14,10), (2,2)]⟩,
  ⟨(65531/3840), [(11,7), (17,12), (18,13), (5,3), (19,14), (8,5), (20,15), (21,16), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (4,3), (15,11), (7,5), (16,12), (2,2)]⟩,
  ⟨(342529/19200), [(8,5), (5,3), (13,9), (9,6), (3,2), (14,10), (6,4), (1,1), (15,11), (10,7), (16,12), (17,13), (4,3), (18,14), (7,5), (19,15), (21,17), (20,16), (11,8), (2,2), (12,9)]⟩,
  ⟨(357403/19200), [(9,6), (15,11), (16,12), (3,2), (17,13), (21,17), (6,4), (18,14), (20,16), (19,15), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (8,6), (2,2), (13,10), (5,4), (14,11)]⟩,
  ⟨(372277/19200), [(10,7), (6,4), (3,2), (11,8), (7,5), (12,9), (1,1), (4,3), (13,10), (14,11), (8,6), (15,12), (21,18), (16,13), (20,17), (2,2), (17,14), (5,4), (19,16), (18,15), (9,7)]⟩,
  ⟨(130179/6400), [(3,2), (12,9), (13,10), (21,18), (7,5), (14,11), (20,17), (15,12), (19,16), (16,13), (1,1), (18,15), (17,14), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9), (6,5)]⟩,
  ⟨(135137/6400), [(16,13), (3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (5,4), (2,2), (21,19), (11,9), (20,18), (12,10), (6,5), (19,17), (13,11), (18,16), (14,12), (17,15), (15,13)]⟩,
  ⟨(475211/21760), [(8,6), (9,7), (21,19), (4,3), (1,1), (10,8), (20,18), (11,9), (19,17), (5,4), (12,10), (18,16), (13,11), (17,15), (14,12), (16,14), (15,13), (2,2), (6,5), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint4Paths2_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (475211/21760) (⟨0, by decide⟩ : Fin 22) (79793/6400)
      ramseyMidpoint4Paths2 = true := by decide +kernel

private def ramseyMidpoint4Paths3 : List (RamseyCell 22) := [
  ⟨(1861447/83200), [(9,7), (19,17), (10,8), (18,16), (4,3), (11,9), (17,15), (12,10), (16,14), (13,11), (15,13), (14,12), (1,1), (5,4), (6,5), (2,2), (7,6), (21,20), (8,7), (20,19), (3,3)]⟩,
  ⟨(2768707/121600), [(10,8), (17,15), (4,3), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (5,4), (1,1), (6,5), (21,20), (2,2), (7,6), (20,19), (8,7), (19,18), (3,3), (9,8), (18,17)]⟩,
  ⟨(1925901/83200), [(4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (7,6), (19,18), (2,2), (8,7), (18,17), (9,8), (17,16), (3,3), (10,9), (16,15), (11,10), (15,14), (12,11), (14,13), (13,12)]⟩,
  ⟨(2862909/121600), [(5,4), (20,19), (1,1), (6,5), (19,18), (7,6), (18,17), (2,2), (8,7), (17,16), (9,8), (16,15), (10,9), (15,14), (3,3), (11,10), (14,13), (12,11), (13,12), (4,4), (21,21)]⟩,
  ⟨(517451/21760), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(1238847/51200), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (15,14), (2,2), (9,8), (14,13), (10,9), (13,12), (11,10), (21,21), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(2671541/108800), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (21,21), (14,13), (9,8), (13,12), (2,2), (10,9), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(1278511/51200), [(6,5), (21,21), (15,14), (7,6), (14,13), (1,1), (8,7), (13,12), (9,8), (20,20), (12,11), (10,9), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5), (16,16)]⟩,
  ⟨(2755827/108800), [(6,5), (14,13), (7,6), (20,20), (13,12), (8,7), (12,11), (1,1), (9,8), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (5,5), (21,22), (15,15)]⟩,
  ⟨(52727/2048), [(7,6), (12,11), (8,7), (11,10), (9,8), (19,19), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14), (6,6), (13,13)]⟩,
  ⟨(2840113/108800), [(8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (4,4), (20,21), (14,14), (5,5), (13,13), (6,6), (19,20), (12,12), (7,7), (11,11)]⟩,
  ⟨(339487/12800), [(17,17), (21,22), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (4,4), (19,20), (13,13), (5,5), (12,12), (6,6), (11,11), (7,7), (10,10), (8,8), (18,19), (9,9)]⟩
]
private theorem ramseyMidpoint4Paths3_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (339487/12800) (⟨0, by decide⟩ : Fin 22) (475211/21760)
      ramseyMidpoint4Paths3 = true := by decide +kernel

private def ramseyMidpoint4Paths4 : List (RamseyCell 22) := [
  ⟨(2924399/108800), [(16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (18,19), (11,11), (6,6), (10,10), (7,7), (9,9), (8,8), (21,23), (17,18)]⟩,
  ⟨(349403/12800), [(15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (18,19), (12,12), (4,4), (11,11), (5,5), (10,10), (6,6), (21,23), (9,9), (7,7), (8,8), (17,18), (16,17), (20,22)]⟩,
  ⟨(177869/6400), [(14,14), (1,1), (13,13), (18,19), (2,2), (12,12), (21,23), (3,3), (11,11), (4,4), (17,18), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (20,22), (16,17), (15,16), (19,21)]⟩,
  ⟨(2377079/83200), [(12,12), (1,1), (17,18), (11,11), (2,2), (20,22), (10,10), (3,3), (16,17), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (19,21), (15,16), (14,15), (18,20), (21,24), (13,14)]⟩,
  ⟨(1503103/51200), [(10,10), (1,1), (19,21), (9,9), (2,2), (15,16), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (18,20), (21,24), (14,15), (13,14), (17,19), (20,23), (12,13), (11,12), (16,18)]⟩,
  ⟨(77533/2560), [(18,20), (8,8), (1,1), (14,15), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (17,19), (20,23), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (9,10)]⟩,
  ⟨(397581/12800), [(13,14), (6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (16,18), (19,22), (12,13), (11,12), (21,25), (15,17), (18,21), (10,11), (9,10), (14,16), (20,24), (8,9), (17,20), (7,8)]⟩,
  ⟨(407497/12800), [(4,4), (1,1), (3,3), (2,2), (18,21), (15,17), (11,12), (10,11), (20,24), (14,16), (17,20), (9,10), (8,9), (13,15), (19,23), (7,8), (16,19), (6,7), (21,26), (12,14), (5,6)]⟩,
  ⟨(417413/12800), [(2,2), (1,1), (17,20), (14,16), (10,11), (9,10), (19,23), (13,15), (21,26), (16,19), (8,9), (7,8), (12,14), (18,22), (6,7), (15,18), (5,6), (20,25), (11,13), (4,5), (3,4)]⟩,
  ⟨33, [(13,15), (16,19), (9,10), (8,9), (18,22), (12,14), (20,25), (15,18), (7,8), (6,7), (11,13), (17,21), (5,6), (14,17), (4,5), (10,12), (19,24), (3,4), (2,3), (21,27), (1,2)]⟩
]
private theorem ramseyMidpoint4Paths4_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (339487/12800)
      ramseyMidpoint4Paths4 = true := by decide +kernel

private def ramseyMidpoint4Join0 := ramseyMidpoint4Paths0 ++ ramseyMidpoint4Paths1
private theorem ramseyMidpoint4Join0_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (79793/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint4Join0 = true := ramseyCellCheck_append ramseyMidpoint4Paths0_checked ramseyMidpoint4Paths1_checked

private def ramseyMidpoint4Join1 := ramseyMidpoint4Paths2 ++ ramseyMidpoint4Paths3
private theorem ramseyMidpoint4Join1_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (339487/12800) (⟨0, by decide⟩ : Fin 22) (79793/6400)
      ramseyMidpoint4Join1 = true := ramseyCellCheck_append ramseyMidpoint4Paths2_checked ramseyMidpoint4Paths3_checked

private def ramseyMidpoint4Join2 := ramseyMidpoint4Join0 ++ ramseyMidpoint4Join1
private theorem ramseyMidpoint4Join2_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (339487/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint4Join2 = true := ramseyCellCheck_append ramseyMidpoint4Join0_checked ramseyMidpoint4Join1_checked

private def ramseyMidpoint4Join3 := ramseyMidpoint4Join2 ++ ramseyMidpoint4Paths4
private theorem ramseyMidpoint4Join3_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint4Join3 = true := ramseyCellCheck_append ramseyMidpoint4Join2_checked ramseyMidpoint4Paths4_checked

private theorem ramseyMidpoint4 : ramseyMaxGap 33 22 (2479/6400) ≤ (5043/640) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint4Join3_checked
  have h := ramseyBound_of_numericCover 33 (2479/6400) (5043/640) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab4 :
    ∀ u ∈ Set.Icc ((309/800) : ℝ) (1243/3200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (309/800) (1243/3200)
  convert ramseyMidpoint4 using 1 <;> norm_num

private def ramseyMidpoint5Paths0 : List (RamseyCell 22) := [
  ⟨(17031/25600), [(18,4), (20,5), (8,1), (12,2), (15,3), (7,1), (17,4), (11,2), (6,1), (14,3), (19,5), (21,6), (5,1), (10,2), (4,1), (3,1), (16,4), (13,3), (2,1), (1,1), (9,2)]⟩,
  ⟨(1479/1024), [(8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (13,3), (18,5), (20,6), (4,1), (9,2), (3,1), (2,1), (15,4), (12,3), (1,1)]⟩,
  ⟨(56919/25600), [(7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (4,1), (12,3), (21,7), (17,5), (19,6), (3,1), (8,2), (2,1), (1,1), (14,4), (11,3)]⟩,
  ⟨(76863/25600), [(10,2), (6,1), (21,7), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (3,1), (11,3), (20,7), (16,5), (18,6), (2,1), (7,2), (1,1), (13,4)]⟩,
  ⟨(2801/768), [(12,3), (9,2), (5,1), (14,4), (20,7), (16,5), (18,6), (4,1), (8,2), (11,3), (3,1), (13,4), (21,8), (7,2), (2,1), (10,3), (15,5), (19,7), (1,1), (17,6), (6,2)]⟩,
  ⟨(220047/51200), [(14,4), (18,6), (16,5), (5,1), (11,3), (8,2), (21,8), (4,1), (13,4), (19,7), (3,1), (15,5), (7,2), (17,6), (10,3), (2,1), (1,1), (6,2), (12,4), (20,8), (9,3)]⟩,
  ⟨(64311/12800), [(5,1), (11,3), (19,7), (8,2), (13,4), (17,6), (15,5), (4,1), (10,3), (7,2), (20,8), (3,1), (12,4), (18,7), (2,1), (14,5), (16,6), (6,2), (9,3), (21,9), (1,1)]⟩,
  ⟨(285759/51200), [(20,8), (4,1), (10,3), (7,2), (18,7), (12,4), (3,1), (16,6), (21,9), (14,5), (9,3), (6,2), (2,1), (19,8), (11,4), (1,1), (17,7), (5,2), (13,5), (15,6), (8,3)]⟩,
  ⟨(429039/70400), [(18,7), (10,3), (4,1), (21,9), (7,2), (16,6), (12,4), (14,5), (3,1), (19,8), (9,3), (6,2), (2,1), (17,7), (11,4), (15,6), (13,5), (1,1), (5,2), (20,9), (8,3)]⟩,
  ⟨(40839/6400), [(4,1), (7,2), (19,8), (9,3), (3,1), (17,7), (6,2), (20,9), (11,4), (15,6), (13,5), (2,1), (8,3), (18,8), (5,2), (21,10), (1,1), (10,4), (16,7), (12,5), (14,6)]⟩,
  ⟨(44583/6400), [(7,2), (17,7), (9,3), (20,9), (3,1), (15,6), (11,4), (6,2), (13,5), (18,8), (21,10), (2,1), (8,3), (5,2), (16,7), (1,1), (10,4), (14,6), (12,5), (19,9), (4,2)]⟩,
  ⟨(1833/256), [(9,3), (15,6), (11,4), (13,5), (3,1), (21,10), (6,2), (18,8), (8,3), (2,1), (16,7), (5,2), (19,9), (10,4), (14,6), (12,5), (1,1), (7,3), (17,8), (4,2), (20,10)]⟩
]
private theorem ramseyMidpoint5Paths0_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (1833/256) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint5Paths0 = true := by decide +kernel

private def ramseyMidpoint5Paths1 : List (RamseyCell 22) := [
  ⟨(49569/6400), [(9,3), (21,10), (13,5), (11,4), (18,8), (3,1), (6,2), (16,7), (8,3), (19,9), (2,1), (14,6), (10,4), (5,2), (12,5), (17,8), (1,1), (20,10), (7,3), (4,2), (15,7)]⟩,
  ⟨(50811/6400), [(6,2), (16,7), (3,1), (19,9), (8,3), (14,6), (10,4), (12,5), (2,1), (20,10), (5,2), (17,8), (7,3), (1,1), (15,7), (21,11), (4,2), (18,9), (9,4), (13,6), (11,5)]⟩,
  ⟨(160667/19200), [(16,7), (6,2), (19,9), (3,1), (14,6), (8,3), (12,5), (10,4), (20,10), (2,1), (17,8), (5,2), (15,7), (21,11), (7,3), (1,1), (18,9), (4,2), (13,6), (9,4), (11,5)]⟩,
  ⟨(55797/6400), [(14,6), (20,10), (3,1), (17,8), (8,3), (12,5), (10,4), (21,11), (5,2), (15,7), (2,1), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (19,10), (4,2), (16,8), (6,3)]⟩,
  ⟨(7025/768), [(17,8), (3,1), (12,5), (8,3), (10,4), (21,11), (15,7), (5,2), (18,9), (2,1), (13,6), (7,3), (11,5), (9,4), (19,10), (1,1), (16,8), (4,2), (14,7), (20,11), (6,3)]⟩,
  ⟨(60783/6400), [(8,3), (10,4), (3,1), (18,9), (15,7), (5,2), (2,1), (13,6), (19,10), (7,3), (11,5), (16,8), (9,4), (4,2), (1,1), (20,11), (14,7), (17,9), (6,3), (21,12), (12,6)]⟩,
  ⟨(190583/19200), [(15,7), (3,1), (13,6), (5,2), (19,10), (16,8), (2,1), (11,5), (7,3), (9,4), (20,11), (14,7), (4,2), (17,9), (1,1), (21,12), (12,6), (6,3), (10,5), (8,4), (18,10)]⟩,
  ⟨(65769/6400), [(19,10), (13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (9,4), (2,1), (17,9), (21,12), (14,7), (4,2), (12,6), (1,1), (18,10), (6,3), (10,5), (15,8), (8,4), (3,2)]⟩,
  ⟨(550911/51200), [(20,11), (11,5), (5,2), (9,4), (7,3), (21,12), (17,9), (14,7), (2,1), (12,6), (4,2), (18,10), (15,8), (1,1), (10,5), (6,3), (8,4), (19,11), (13,7), (3,2), (16,9)]⟩,
  ⟨(216109/19200), [(5,2), (14,7), (9,4), (7,3), (18,10), (2,1), (12,6), (15,8), (19,11), (4,2), (10,5), (6,3), (8,4), (1,1), (20,12), (16,9), (13,7), (21,13), (3,2), (11,6), (17,10)]⟩,
  ⟨(75741/6400), [(15,8), (19,11), (12,6), (2,1), (20,12), (10,5), (16,9), (4,2), (8,4), (13,7), (21,13), (6,3), (1,1), (17,10), (11,6), (14,8), (3,2), (18,11), (9,5), (5,3), (7,4)]⟩,
  ⟨(237277/19200), [(20,12), (16,9), (10,5), (2,1), (21,13), (13,7), (8,4), (4,2), (6,3), (17,10), (11,6), (1,1), (14,8), (18,11), (9,5), (3,2), (19,12), (7,4), (5,3), (15,9), (12,7)]⟩
]
private theorem ramseyMidpoint5Paths1_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (237277/19200) (⟨0, by decide⟩ : Fin 22) (1833/256)
      ramseyMidpoint5Paths1 = true := by decide +kernel

private def ramseyMidpoint5Paths2 : List (RamseyCell 22) := [
  ⟨(50447/3840), [(13,7), (17,10), (8,4), (2,1), (18,11), (6,3), (4,2), (14,8), (11,6), (19,12), (15,9), (20,13), (9,5), (1,1), (12,7), (21,14), (7,4), (3,2), (5,3), (16,10), (10,6)]⟩,
  ⟨(267193/19200), [(11,6), (20,13), (6,3), (2,1), (4,2), (21,14), (15,9), (9,5), (12,7), (16,10), (7,4), (1,1), (17,11), (5,3), (3,2), (13,8), (10,6), (18,12), (14,9), (19,13), (8,5)]⟩,
  ⟨(1222569/83200), [(16,10), (4,2), (2,1), (12,7), (9,5), (17,11), (13,8), (7,4), (18,12), (10,6), (19,13), (5,3), (1,1), (3,2), (14,9), (20,14), (21,15), (8,5), (11,7), (15,10), (6,4)]⟩,
  ⟨(297109/19200), [(2,1), (13,8), (19,13), (20,14), (21,15), (7,4), (10,6), (14,9), (5,3), (15,10), (3,2), (1,1), (11,7), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (18,13), (4,3)]⟩,
  ⟨(312067/19200), [(10,6), (7,4), (15,10), (11,7), (5,3), (16,11), (8,5), (17,12), (3,2), (1,1), (12,8), (18,13), (19,14), (20,15), (6,4), (9,6), (21,16), (13,9), (4,3), (14,10), (2,2)]⟩,
  ⟨(13081/768), [(11,7), (17,12), (18,13), (19,14), (5,3), (8,5), (20,15), (21,16), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (4,3), (15,11), (7,5), (16,12), (2,2)]⟩,
  ⟨(341983/19200), [(8,5), (5,3), (13,9), (9,6), (3,2), (14,10), (6,4), (15,11), (1,1), (10,7), (16,12), (17,13), (18,14), (4,3), (7,5), (19,15), (21,17), (20,16), (11,8), (2,2), (12,9)]⟩,
  ⟨(356941/19200), [(9,6), (15,11), (16,12), (17,13), (3,2), (21,17), (6,4), (18,14), (20,16), (19,15), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (8,6), (2,2), (13,10), (5,4), (14,11)]⟩,
  ⟨(371899/19200), [(10,7), (6,4), (3,2), (11,8), (7,5), (1,1), (12,9), (4,3), (13,10), (8,6), (14,11), (15,12), (21,18), (16,13), (2,2), (20,17), (5,4), (17,14), (19,16), (18,15), (9,7)]⟩,
  ⟨(129941/6400), [(3,2), (12,9), (21,18), (13,10), (7,5), (20,17), (14,11), (19,16), (15,12), (18,15), (16,13), (1,1), (17,14), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9), (6,5)]⟩,
  ⟨(1757859/83200), [(7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (21,19), (5,4), (11,9), (20,18), (2,2), (12,10), (19,17), (6,5), (13,11), (18,16), (14,12), (17,15), (15,13), (16,14), (3,3)]⟩,
  ⟨(1822677/83200), [(8,6), (21,19), (9,7), (4,3), (1,1), (20,18), (10,8), (19,17), (11,9), (5,4), (18,16), (12,10), (17,15), (13,11), (16,14), (14,12), (15,13), (2,2), (6,5), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint5Paths2_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (1822677/83200) (⟨0, by decide⟩ : Fin 22) (237277/19200)
      ramseyMidpoint5Paths2 = true := by decide +kernel

private def ramseyMidpoint5Paths3 : List (RamseyCell 22) := [
  ⟨(1014987/44800), [(18,16), (10,8), (4,3), (17,15), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (1,1), (5,4), (6,5), (2,2), (21,20), (7,6), (20,19), (8,7), (3,3), (19,18), (9,8)]⟩,
  ⟨(442267/19200), [(4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (2,2), (7,6), (19,18), (8,7), (18,17), (9,8), (17,16), (3,3), (10,9), (16,15), (11,10), (15,14), (12,11), (14,13), (13,12)]⟩,
  ⟨(2857323/121600), [(5,4), (20,19), (1,1), (6,5), (19,18), (7,6), (18,17), (2,2), (8,7), (17,16), (9,8), (16,15), (10,9), (15,14), (3,3), (11,10), (14,13), (12,11), (13,12), (4,4), (21,21)]⟩,
  ⟨(516261/21760), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(1236159/51200), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (15,14), (2,2), (9,8), (14,13), (10,9), (13,12), (21,21), (11,10), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(2666067/108800), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (21,21), (14,13), (9,8), (2,2), (13,12), (10,9), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(1276047/51200), [(16,15), (6,5), (21,21), (15,14), (7,6), (1,1), (14,13), (8,7), (13,12), (9,8), (12,11), (10,9), (20,20), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5)]⟩,
  ⟨(2750829/108800), [(6,5), (14,13), (7,6), (20,20), (13,12), (8,7), (12,11), (1,1), (9,8), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (21,22), (5,5), (15,15)]⟩,
  ⟨(263187/10240), [(7,6), (12,11), (8,7), (11,10), (19,19), (9,8), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14), (6,6), (13,13)]⟩,
  ⟨(2835591/108800), [(8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (20,21), (4,4), (14,14), (5,5), (13,13), (6,6), (19,20), (12,12), (7,7), (11,11)]⟩,
  ⟨(338871/12800), [(17,17), (21,22), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (4,4), (19,20), (13,13), (5,5), (12,12), (6,6), (11,11), (7,7), (10,10), (8,8), (18,19), (9,9)]⟩,
  ⟨(2920353/108800), [(16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (18,19), (11,11), (6,6), (10,10), (7,7), (9,9), (8,8), (21,23), (17,18)]⟩
]
private theorem ramseyMidpoint5Paths3_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (2920353/108800) (⟨0, by decide⟩ : Fin 22) (1822677/83200)
      ramseyMidpoint5Paths3 = true := by decide +kernel

private def ramseyMidpoint5Paths4 : List (RamseyCell 22) := [
  ⟨(1395711/51200), [(20,21), (15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (12,12), (4,4), (18,19), (11,11), (5,5), (10,10), (6,6), (9,9), (7,7), (8,8), (21,23), (17,18), (16,17)]⟩,
  ⟨(177603/6400), [(14,14), (1,1), (13,13), (18,19), (2,2), (12,12), (21,23), (3,3), (11,11), (4,4), (17,18), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (20,22), (16,17), (15,16), (19,21)]⟩,
  ⟨(2374713/83200), [(12,12), (1,1), (17,18), (11,11), (2,2), (20,22), (10,10), (3,3), (16,17), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (19,21), (15,16), (14,15), (18,20), (21,24), (13,14)]⟩,
  ⟨(2071977/70400), [(16,17), (10,10), (1,1), (19,21), (9,9), (2,2), (15,16), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (18,20), (21,24), (14,15), (13,14), (17,19), (20,23), (12,13), (11,12)]⟩,
  ⟨(504219/16640), [(8,8), (14,15), (1,1), (7,7), (2,2), (6,6), (3,3), (5,5), (20,23), (4,4), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (18,21), (9,10)]⟩,
  ⟨(199463/6400), [(5,5), (1,1), (19,22), (4,4), (2,2), (3,3), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (14,16), (9,10), (20,24), (17,20), (8,9), (7,8), (13,15), (6,7)]⟩,
  ⟨(204813/6400), [(15,17), (3,3), (1,1), (2,2), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (13,15), (19,23), (8,9), (16,19), (7,8), (21,26), (12,14), (6,7), (5,6), (18,22), (4,5)]⟩,
  ⟨(210327/6400), [(1,1), (10,11), (19,23), (21,26), (9,10), (13,15), (16,19), (8,9), (18,22), (12,14), (7,8), (15,18), (20,25), (6,7), (11,13), (5,6), (4,5), (17,21), (14,17), (3,4), (2,3)]⟩,
  ⟨33, [(13,15), (16,19), (9,10), (8,9), (18,22), (12,14), (20,25), (15,18), (7,8), (6,7), (11,13), (17,21), (5,6), (14,17), (4,5), (10,12), (19,24), (3,4), (2,3), (21,27), (1,2)]⟩
]
private theorem ramseyMidpoint5Paths4_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (2920353/108800)
      ramseyMidpoint5Paths4 = true := by decide +kernel

private def ramseyMidpoint5Join0 := ramseyMidpoint5Paths0 ++ ramseyMidpoint5Paths1
private theorem ramseyMidpoint5Join0_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (237277/19200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint5Join0 = true := ramseyCellCheck_append ramseyMidpoint5Paths0_checked ramseyMidpoint5Paths1_checked

private def ramseyMidpoint5Join1 := ramseyMidpoint5Paths2 ++ ramseyMidpoint5Paths3
private theorem ramseyMidpoint5Join1_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (2920353/108800) (⟨0, by decide⟩ : Fin 22) (237277/19200)
      ramseyMidpoint5Join1 = true := ramseyCellCheck_append ramseyMidpoint5Paths2_checked ramseyMidpoint5Paths3_checked

private def ramseyMidpoint5Join2 := ramseyMidpoint5Join0 ++ ramseyMidpoint5Join1
private theorem ramseyMidpoint5Join2_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (2920353/108800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint5Join2 = true := ramseyCellCheck_append ramseyMidpoint5Join0_checked ramseyMidpoint5Join1_checked

private def ramseyMidpoint5Join3 := ramseyMidpoint5Join2 ++ ramseyMidpoint5Paths4
private theorem ramseyMidpoint5Join3_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint5Join3 = true := ramseyCellCheck_append ramseyMidpoint5Join2_checked ramseyMidpoint5Paths4_checked

private theorem ramseyMidpoint5 : ramseyMaxGap 33 22 (2493/6400) ≤ (5043/640) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint5Join3_checked
  have h := ramseyBound_of_numericCover 33 (2493/6400) (5043/640) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab5 :
    ∀ u ∈ Set.Icc ((1243/3200) : ℝ) (25/64), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1243/3200) (25/64)
  convert ramseyMidpoint5 using 1 <;> norm_num

private def ramseyMidpoint6Paths0 : List (RamseyCell 22) := [
  ⟨(15799/25600), [(9,1), (18,4), (20,5), (8,1), (12,2), (15,3), (7,1), (17,4), (11,2), (6,1), (14,3), (19,5), (21,6), (5,1), (10,2), (4,1), (3,1), (16,4), (13,3), (2,1), (1,1)]⟩,
  ⟨(7171/5120), [(8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (13,3), (18,5), (20,6), (4,1), (9,2), (3,1), (2,1), (15,4), (12,3), (1,1)]⟩,
  ⟨(55911/25600), [(7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (4,1), (12,3), (21,7), (17,5), (19,6), (3,1), (8,2), (2,1), (1,1), (14,4), (11,3)]⟩,
  ⟨(75967/25600), [(13,3), (10,2), (6,1), (21,7), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (3,1), (11,3), (20,7), (16,5), (18,6), (2,1), (7,2), (1,1)]⟩,
  ⟨(13837/3840), [(12,3), (9,2), (5,1), (14,4), (20,7), (16,5), (18,6), (4,1), (8,2), (11,3), (3,1), (13,4), (21,8), (7,2), (2,1), (10,3), (15,5), (19,7), (1,1), (17,6), (6,2)]⟩,
  ⟨(217583/51200), [(14,4), (18,6), (16,5), (5,1), (11,3), (8,2), (21,8), (4,1), (13,4), (19,7), (3,1), (15,5), (17,6), (7,2), (10,3), (2,1), (1,1), (6,2), (12,4), (20,8), (9,3)]⟩,
  ⟨(12739/2560), [(5,1), (11,3), (19,7), (8,2), (13,4), (17,6), (15,5), (4,1), (10,3), (7,2), (20,8), (3,1), (12,4), (18,7), (2,1), (14,5), (16,6), (6,2), (9,3), (21,9), (1,1)]⟩,
  ⟨(283071/51200), [(20,8), (4,1), (10,3), (7,2), (18,7), (12,4), (3,1), (16,6), (21,9), (14,5), (9,3), (6,2), (2,1), (19,8), (11,4), (1,1), (17,7), (5,2), (13,5), (15,6), (8,3)]⟩,
  ⟨(739737/121600), [(10,3), (21,9), (4,1), (16,6), (12,4), (7,2), (14,5), (19,8), (3,1), (9,3), (6,2), (17,7), (2,1), (11,4), (15,6), (13,5), (20,9), (1,1), (5,2), (8,3), (18,8)]⟩,
  ⟨(40447/6400), [(4,1), (7,2), (19,8), (9,3), (3,1), (17,7), (6,2), (20,9), (11,4), (15,6), (13,5), (2,1), (8,3), (18,8), (5,2), (21,10), (1,1), (10,4), (16,7), (12,5), (14,6)]⟩,
  ⟨(44261/6400), [(7,2), (17,7), (20,9), (9,3), (3,1), (15,6), (11,4), (6,2), (13,5), (18,8), (21,10), (2,1), (8,3), (5,2), (16,7), (1,1), (10,4), (14,6), (12,5), (19,9), (4,2)]⟩,
  ⟨(45461/6400), [(9,3), (15,6), (11,4), (13,5), (3,1), (21,10), (6,2), (18,8), (8,3), (2,1), (16,7), (5,2), (19,9), (10,4), (14,6), (12,5), (1,1), (7,3), (17,8), (4,2), (20,10)]⟩
]
private theorem ramseyMidpoint6Paths0_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (45461/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint6Paths0 = true := by decide +kernel

private def ramseyMidpoint6Paths1 : List (RamseyCell 22) := [
  ⟨(1971/256), [(9,3), (21,10), (13,5), (11,4), (18,8), (3,1), (6,2), (16,7), (8,3), (19,9), (2,1), (14,6), (10,4), (5,2), (12,5), (17,8), (1,1), (20,10), (7,3), (4,2), (15,7)]⟩,
  ⟨(2019/256), [(6,2), (16,7), (3,1), (19,9), (8,3), (14,6), (10,4), (12,5), (2,1), (20,10), (5,2), (17,8), (7,3), (1,1), (15,7), (21,11), (4,2), (18,9), (9,4), (13,6), (11,5)]⟩,
  ⟨(54289/6400), [(6,2), (3,1), (14,6), (8,3), (20,10), (12,5), (10,4), (17,8), (2,1), (5,2), (21,11), (15,7), (7,3), (18,9), (1,1), (13,6), (9,4), (4,2), (11,5), (16,8), (19,10)]⟩,
  ⟨(55489/6400), [(14,6), (20,10), (3,1), (17,8), (8,3), (12,5), (10,4), (21,11), (5,2), (15,7), (2,1), (18,9), (7,3), (13,6), (9,4), (11,5), (1,1), (19,10), (4,2), (16,8), (6,3)]⟩,
  ⟨(59303/6400), [(12,5), (3,1), (8,3), (21,11), (10,4), (15,7), (18,9), (5,2), (2,1), (13,6), (7,3), (11,5), (19,10), (9,4), (16,8), (1,1), (4,2), (20,11), (14,7), (6,3), (17,9)]⟩,
  ⟨(60503/6400), [(8,3), (10,4), (3,1), (18,9), (15,7), (5,2), (2,1), (13,6), (19,10), (7,3), (11,5), (16,8), (9,4), (4,2), (1,1), (20,11), (14,7), (17,9), (6,3), (21,12), (12,6)]⟩,
  ⟨(64317/6400), [(3,1), (19,10), (13,6), (5,2), (16,8), (11,5), (2,1), (7,3), (20,11), (9,4), (14,7), (17,9), (21,12), (4,2), (1,1), (12,6), (6,3), (10,5), (18,10), (8,4), (15,8)]⟩,
  ⟨(65517/6400), [(19,10), (13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (9,4), (2,1), (17,9), (21,12), (14,7), (4,2), (1,1), (12,6), (18,10), (6,3), (10,5), (15,8), (8,4), (3,2)]⟩,
  ⟨(1182193/108800), [(11,5), (5,2), (21,12), (9,4), (17,9), (7,3), (14,7), (2,1), (18,10), (12,6), (4,2), (15,8), (10,5), (1,1), (6,3), (19,11), (8,4), (13,7), (16,9), (20,12), (3,2)]⟩,
  ⟨(221101/19200), [(5,2), (7,3), (18,10), (12,6), (15,8), (2,1), (19,11), (10,5), (4,2), (20,12), (8,4), (6,3), (16,9), (13,7), (1,1), (21,13), (17,10), (11,6), (3,2), (14,8), (9,5)]⟩,
  ⟨(230143/19200), [(12,6), (20,12), (2,1), (10,5), (16,9), (21,13), (13,7), (4,2), (8,4), (6,3), (17,10), (1,1), (11,6), (14,8), (18,11), (3,2), (9,5), (5,3), (7,4), (19,12), (15,9)]⟩,
  ⟨(1352669/108800), [(16,9), (10,5), (13,7), (2,1), (8,4), (17,10), (4,2), (6,3), (11,6), (14,8), (18,11), (1,1), (19,12), (9,5), (15,9), (3,2), (7,4), (12,7), (5,3), (20,13), (21,14)]⟩
]
private theorem ramseyMidpoint6Paths1_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (1352669/108800) (⟨0, by decide⟩ : Fin 22) (45461/6400)
      ramseyMidpoint6Paths1 = true := by decide +kernel

private def ramseyMidpoint6Paths2 : List (RamseyCell 22) := [
  ⟨(1437907/108800), [(8,4), (18,11), (2,1), (14,8), (6,3), (4,2), (11,6), (19,12), (20,13), (15,9), (9,5), (21,14), (1,1), (12,7), (7,4), (3,2), (16,10), (5,3), (10,6), (13,8), (17,11)]⟩,
  ⟨(266227/19200), [(11,6), (20,13), (6,3), (2,1), (4,2), (21,14), (15,9), (9,5), (12,7), (16,10), (7,4), (1,1), (17,11), (5,3), (3,2), (13,8), (10,6), (18,12), (14,9), (19,13), (8,5)]⟩,
  ⟨(1217291/83200), [(16,10), (4,2), (2,1), (12,7), (9,5), (17,11), (13,8), (7,4), (18,12), (10,6), (19,13), (5,3), (1,1), (3,2), (14,9), (20,14), (21,15), (8,5), (11,7), (15,10), (6,4)]⟩,
  ⟨(296311/19200), [(2,1), (13,8), (19,13), (20,14), (21,15), (7,4), (10,6), (14,9), (5,3), (15,10), (3,2), (1,1), (11,7), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (18,13), (4,3)]⟩,
  ⟨(311353/19200), [(10,6), (7,4), (15,10), (11,7), (5,3), (16,11), (8,5), (17,12), (3,2), (1,1), (12,8), (18,13), (19,14), (20,15), (6,4), (9,6), (21,16), (13,9), (4,3), (14,10), (2,2)]⟩,
  ⟨(65279/3840), [(11,7), (17,12), (18,13), (19,14), (5,3), (8,5), (20,15), (21,16), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (4,3), (15,11), (7,5), (16,12), (2,2)]⟩,
  ⟨(341437/19200), [(8,5), (5,3), (13,9), (9,6), (3,2), (14,10), (6,4), (15,11), (1,1), (10,7), (16,12), (17,13), (18,14), (4,3), (7,5), (19,15), (21,17), (20,16), (11,8), (2,2), (12,9)]⟩,
  ⟨(118713/6400), [(9,6), (15,11), (16,12), (17,13), (3,2), (21,17), (6,4), (18,14), (20,16), (19,15), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (8,6), (2,2), (13,10), (5,4), (14,11)]⟩,
  ⟨(371521/19200), [(10,7), (6,4), (3,2), (11,8), (7,5), (1,1), (12,9), (4,3), (13,10), (14,11), (8,6), (21,18), (15,12), (20,17), (16,13), (2,2), (19,16), (17,14), (5,4), (18,15), (9,7)]⟩,
  ⟨(129703/6400), [(3,2), (12,9), (21,18), (13,10), (7,5), (20,17), (14,11), (19,16), (15,12), (18,15), (16,13), (1,1), (17,14), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9), (6,5)]⟩,
  ⟨(1754401/83200), [(7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (21,19), (5,4), (11,9), (20,18), (2,2), (12,10), (19,17), (6,5), (13,11), (18,16), (14,12), (17,15), (15,13), (16,14), (3,3)]⟩,
  ⟨(1819583/83200), [(8,6), (21,19), (9,7), (20,18), (4,3), (10,8), (19,17), (1,1), (11,9), (18,16), (5,4), (12,10), (17,15), (13,11), (16,14), (14,12), (15,13), (2,2), (6,5), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint6Paths2_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (1819583/83200) (⟨0, by decide⟩ : Fin 22) (1352669/108800)
      ramseyMidpoint6Paths2 = true := by decide +kernel

private def ramseyMidpoint6Paths3 : List (RamseyCell 22) := [
  ⟨(1012243/44800), [(19,17), (9,7), (18,16), (10,8), (4,3), (17,15), (11,9), (16,14), (12,10), (15,13), (13,11), (1,1), (14,12), (5,4), (6,5), (2,2), (21,20), (7,6), (3,3), (20,19), (8,7)]⟩,
  ⟨(441343/19200), [(12,10), (14,12), (13,11), (4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (2,2), (7,6), (19,18), (8,7), (18,17), (3,3), (9,8), (17,16), (10,9), (16,15), (11,10), (15,14)]⟩,
  ⟨(2851737/121600), [(5,4), (20,19), (1,1), (6,5), (19,18), (7,6), (18,17), (2,2), (8,7), (17,16), (9,8), (16,15), (10,9), (15,14), (3,3), (11,10), (14,13), (12,11), (13,12), (4,4), (21,21)]⟩,
  ⟨(515071/21760), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(1233471/51200), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (15,14), (2,2), (9,8), (14,13), (10,9), (21,21), (13,12), (11,10), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(2660593/108800), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (21,21), (14,13), (9,8), (2,2), (13,12), (10,9), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(1273583/51200), [(16,15), (6,5), (21,21), (15,14), (7,6), (1,1), (14,13), (8,7), (13,12), (9,8), (12,11), (10,9), (20,20), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5)]⟩,
  ⟨(2745831/108800), [(6,5), (14,13), (7,6), (20,20), (13,12), (8,7), (12,11), (1,1), (9,8), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (21,22), (5,5), (15,15)]⟩,
  ⟨(262739/10240), [(7,6), (12,11), (8,7), (11,10), (19,19), (9,8), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14), (6,6), (13,13)]⟩,
  ⟨(2831069/108800), [(8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (20,21), (4,4), (14,14), (5,5), (13,13), (6,6), (19,20), (12,12), (7,7), (11,11)]⟩,
  ⟨(67651/2560), [(17,17), (21,22), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (4,4), (19,20), (13,13), (5,5), (12,12), (6,6), (11,11), (7,7), (10,10), (8,8), (18,19), (9,9)]⟩,
  ⟨(2916307/108800), [(16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (18,19), (11,11), (6,6), (10,10), (7,7), (9,9), (8,8), (21,23), (17,18)]⟩
]
private theorem ramseyMidpoint6Paths3_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (2916307/108800) (⟨0, by decide⟩ : Fin 22) (1819583/83200)
      ramseyMidpoint6Paths3 = true := by decide +kernel

private def ramseyMidpoint6Paths4 : List (RamseyCell 22) := [
  ⟨(1393919/51200), [(20,21), (15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (12,12), (4,4), (18,19), (11,11), (5,5), (10,10), (6,6), (9,9), (7,7), (21,23), (8,8), (17,18), (16,17)]⟩,
  ⟨(177337/6400), [(14,14), (18,19), (1,1), (13,13), (21,23), (2,2), (12,12), (3,3), (11,11), (17,18), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (20,22), (16,17), (15,16), (19,21)]⟩,
  ⟨(2372347/83200), [(12,12), (1,1), (17,18), (11,11), (2,2), (20,22), (10,10), (3,3), (16,17), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (19,21), (15,16), (14,15), (18,20), (21,24), (13,14)]⟩,
  ⟨(2070283/70400), [(16,17), (10,10), (1,1), (19,21), (9,9), (2,2), (15,16), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (18,20), (21,24), (14,15), (13,14), (17,19), (20,23), (12,13), (11,12)]⟩,
  ⟨(503673/16640), [(8,8), (14,15), (1,1), (7,7), (2,2), (6,6), (3,3), (5,5), (20,23), (4,4), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (18,21), (9,10)]⟩,
  ⟨(199141/6400), [(5,5), (1,1), (19,22), (4,4), (2,2), (16,18), (3,3), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (14,16), (20,24), (9,10), (17,20), (8,9), (7,8), (13,15), (6,7)]⟩,
  ⟨(204393/6400), [(15,17), (3,3), (1,1), (2,2), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (13,15), (19,23), (8,9), (16,19), (7,8), (21,26), (12,14), (6,7), (5,6), (18,22), (4,5)]⟩,
  ⟨(209963/6400), [(1,1), (10,11), (19,23), (21,26), (9,10), (13,15), (16,19), (8,9), (18,22), (12,14), (7,8), (15,18), (20,25), (6,7), (11,13), (5,6), (4,5), (17,21), (14,17), (3,4), (2,3)]⟩,
  ⟨33, [(13,15), (16,19), (9,10), (8,9), (18,22), (12,14), (20,25), (15,18), (7,8), (6,7), (11,13), (17,21), (5,6), (14,17), (4,5), (10,12), (19,24), (3,4), (2,3), (21,27), (1,2)]⟩
]
private theorem ramseyMidpoint6Paths4_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (2916307/108800)
      ramseyMidpoint6Paths4 = true := by decide +kernel

private def ramseyMidpoint6Join0 := ramseyMidpoint6Paths0 ++ ramseyMidpoint6Paths1
private theorem ramseyMidpoint6Join0_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (1352669/108800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint6Join0 = true := ramseyCellCheck_append ramseyMidpoint6Paths0_checked ramseyMidpoint6Paths1_checked

private def ramseyMidpoint6Join1 := ramseyMidpoint6Paths2 ++ ramseyMidpoint6Paths3
private theorem ramseyMidpoint6Join1_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (2916307/108800) (⟨0, by decide⟩ : Fin 22) (1352669/108800)
      ramseyMidpoint6Join1 = true := ramseyCellCheck_append ramseyMidpoint6Paths2_checked ramseyMidpoint6Paths3_checked

private def ramseyMidpoint6Join2 := ramseyMidpoint6Join0 ++ ramseyMidpoint6Join1
private theorem ramseyMidpoint6Join2_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (2916307/108800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint6Join2 = true := ramseyCellCheck_append ramseyMidpoint6Join0_checked ramseyMidpoint6Join1_checked

private def ramseyMidpoint6Join3 := ramseyMidpoint6Join2 ++ ramseyMidpoint6Paths4
private theorem ramseyMidpoint6Join3_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint6Join3 = true := ramseyCellCheck_append ramseyMidpoint6Join2_checked ramseyMidpoint6Paths4_checked

private theorem ramseyMidpoint6 : ramseyMaxGap 33 22 (2507/6400) ≤ (5043/640) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint6Join3_checked
  have h := ramseyBound_of_numericCover 33 (2507/6400) (5043/640) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab6 :
    ∀ u ∈ Set.Icc ((25/64) : ℝ) (1257/3200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (25/64) (1257/3200)
  convert ramseyMidpoint6 using 1 <;> norm_num

private def ramseyMidpoint7Paths0 : List (RamseyCell 22) := [
  ⟨(4427/6400), [(20,5), (15,3), (8,1), (12,2), (7,1), (17,4), (11,2), (19,5), (21,6), (6,1), (14,3), (5,1), (10,2), (4,1), (16,4), (13,3), (3,1), (2,1), (18,5), (9,2), (1,1)]⟩,
  ⟨(69183/51200), [(8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (13,3), (18,5), (20,6), (4,1), (9,2), (3,1), (2,1), (15,4), (12,3), (1,1)]⟩,
  ⟨(109519/51200), [(7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (4,1), (12,3), (21,7), (17,5), (19,6), (3,1), (8,2), (2,1), (1,1), (14,4), (11,3)]⟩,
  ⟨(29971/10240), [(13,3), (10,2), (6,1), (21,7), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (3,1), (11,3), (20,7), (16,5), (18,6), (2,1), (7,2), (1,1)]⟩,
  ⟨(377861/108800), [(6,1), (12,3), (9,2), (5,1), (20,7), (14,4), (4,1), (18,6), (16,5), (8,2), (11,3), (3,1), (7,2), (21,8), (13,4), (2,1), (10,3), (1,1), (19,7), (15,5), (17,6)]⟩,
  ⟨(215119/51200), [(14,4), (18,6), (16,5), (5,1), (11,3), (8,2), (21,8), (4,1), (13,4), (19,7), (3,1), (15,5), (17,6), (7,2), (10,3), (2,1), (1,1), (6,2), (12,4), (20,8), (9,3)]⟩,
  ⟨(209423/44800), [(5,1), (11,3), (19,7), (8,2), (13,4), (4,1), (17,6), (15,5), (10,3), (7,2), (3,1), (20,8), (12,4), (2,1), (18,7), (6,2), (14,5), (16,6), (9,3), (1,1), (21,9)]⟩,
  ⟨(368341/70400), [(8,2), (17,6), (13,4), (15,5), (4,1), (20,8), (10,3), (7,2), (3,1), (18,7), (12,4), (16,6), (2,1), (14,5), (6,2), (21,9), (9,3), (1,1), (19,8), (5,2), (11,4)]⟩,
  ⟨(73163/12800), [(4,1), (10,3), (18,7), (7,2), (12,4), (21,9), (16,6), (14,5), (3,1), (9,3), (6,2), (19,8), (2,1), (11,4), (17,7), (1,1), (13,5), (15,6), (5,2), (8,3), (20,9)]⟩,
  ⟨(320719/51200), [(12,4), (4,1), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (11,4), (20,9), (15,6), (2,1), (13,5), (8,3), (5,2), (1,1), (18,8), (21,10), (10,4), (16,7)]⟩,
  ⟨(88701/12800), [(4,1), (7,2), (17,7), (20,9), (9,3), (3,1), (15,6), (11,4), (6,2), (13,5), (21,10), (18,8), (2,1), (8,3), (5,2), (16,7), (1,1), (10,4), (14,6), (19,9), (12,5)]⟩,
  ⟨(90479/12800), [(15,6), (9,3), (13,5), (11,4), (21,10), (3,1), (18,8), (6,2), (2,1), (16,7), (8,3), (19,9), (5,2), (14,6), (10,4), (12,5), (1,1), (17,8), (7,3), (20,10), (4,2)]⟩
]
private theorem ramseyMidpoint7Paths0_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (90479/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Paths0 = true := by decide +kernel

private def ramseyMidpoint7Paths1 : List (RamseyCell 22) := [
  ⟨(350223/44800), [(9,3), (13,5), (18,8), (11,4), (3,1), (6,2), (16,7), (19,9), (8,3), (2,1), (14,6), (10,4), (5,2), (12,5), (20,10), (17,8), (1,1), (7,3), (4,2), (15,7), (21,11)]⟩,
  ⟨(401391/51200), [(11,4), (6,2), (3,1), (16,7), (19,9), (8,3), (14,6), (2,1), (10,4), (12,5), (5,2), (20,10), (17,8), (1,1), (7,3), (15,7), (4,2), (21,11), (9,4), (13,6), (18,9)]⟩,
  ⟨(441727/51200), [(6,2), (3,1), (14,6), (20,10), (8,3), (12,5), (17,8), (10,4), (2,1), (5,2), (21,11), (15,7), (18,9), (7,3), (1,1), (13,6), (9,4), (4,2), (11,5), (19,10), (16,8)]⟩,
  ⟨(11813/1280), [(12,5), (3,1), (8,3), (21,11), (10,4), (15,7), (18,9), (5,2), (2,1), (13,6), (7,3), (19,10), (11,5), (9,4), (16,8), (1,1), (4,2), (20,11), (14,7), (6,3), (17,9)]⟩,
  ⟨(60223/6400), [(21,11), (12,5), (8,3), (3,1), (10,4), (18,9), (15,7), (5,2), (2,1), (13,6), (19,10), (7,3), (11,5), (16,8), (9,4), (1,1), (4,2), (20,11), (14,7), (17,9), (6,3)]⟩,
  ⟨(64107/6400), [(3,1), (19,10), (13,6), (5,2), (16,8), (11,5), (2,1), (7,3), (20,11), (9,4), (14,7), (17,9), (21,12), (4,2), (1,1), (12,6), (6,3), (10,5), (18,10), (8,4), (15,8)]⟩,
  ⟨(13053/1280), [(3,1), (19,10), (13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (2,1), (9,4), (21,12), (17,9), (14,7), (4,2), (1,1), (12,6), (18,10), (6,3), (10,5), (15,8), (8,4)]⟩,
  ⟨(1176719/108800), [(11,5), (5,2), (21,12), (9,4), (17,9), (7,3), (14,7), (2,1), (18,10), (12,6), (4,2), (15,8), (10,5), (1,1), (6,3), (19,11), (8,4), (13,7), (16,9), (20,12), (3,2)]⟩,
  ⟨(219883/19200), [(5,2), (7,3), (18,10), (12,6), (15,8), (2,1), (19,11), (10,5), (4,2), (20,12), (8,4), (6,3), (16,9), (13,7), (1,1), (21,13), (17,10), (11,6), (3,2), (14,8), (9,5)]⟩,
  ⟨(612591/51200), [(12,6), (20,12), (16,9), (2,1), (10,5), (21,13), (13,7), (4,2), (8,4), (6,3), (17,10), (1,1), (11,6), (14,8), (18,11), (3,2), (9,5), (19,12), (5,3), (7,4), (15,9)]⟩,
  ⟨(48869/3840), [(10,5), (13,7), (2,1), (17,10), (8,4), (4,2), (6,3), (18,11), (14,8), (11,6), (19,12), (1,1), (9,5), (15,9), (3,2), (20,13), (7,4), (12,7), (5,3), (21,14), (16,10)]⟩,
  ⟨(85433/6400), [(18,11), (8,4), (2,1), (14,8), (6,3), (19,12), (4,2), (11,6), (20,13), (15,9), (21,14), (9,5), (12,7), (1,1), (16,10), (7,4), (3,2), (5,3), (17,11), (13,8), (10,6)]⟩
]
private theorem ramseyMidpoint7Paths1_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (85433/6400) (⟨0, by decide⟩ : Fin 22) (90479/12800)
      ramseyMidpoint7Paths1 = true := by decide +kernel

private def ramseyMidpoint7Paths2 : List (RamseyCell 22) := [
  ⟨(178763/12800), [(11,6), (21,14), (6,3), (15,9), (2,1), (4,2), (9,5), (12,7), (16,10), (17,11), (7,4), (1,1), (13,8), (5,3), (3,2), (10,6), (18,12), (19,13), (14,9), (8,5), (20,14)]⟩,
  ⟨(189799/12800), [(12,7), (4,2), (2,1), (9,5), (17,11), (18,12), (13,8), (7,4), (19,13), (10,6), (20,14), (5,3), (14,9), (21,15), (1,1), (3,2), (8,5), (11,7), (15,10), (16,11), (6,4)]⟩,
  ⟨(295513/19200), [(2,1), (19,13), (13,8), (20,14), (21,15), (7,4), (10,6), (14,9), (5,3), (15,10), (3,2), (1,1), (11,7), (8,5), (16,11), (12,8), (6,4), (17,12), (9,6), (18,13), (4,3)]⟩,
  ⟨(310639/19200), [(2,1), (10,6), (7,4), (15,10), (11,7), (5,3), (16,11), (8,5), (17,12), (3,2), (1,1), (18,13), (12,8), (19,14), (20,15), (6,4), (21,16), (9,6), (13,9), (4,3), (14,10)]⟩,
  ⟨(65153/3840), [(17,12), (11,7), (18,13), (19,14), (5,3), (20,15), (8,5), (21,16), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (4,3), (15,11), (7,5), (16,12), (2,2)]⟩,
  ⟨(112547/6400), [(12,8), (8,5), (5,3), (13,9), (3,2), (9,6), (14,10), (6,4), (1,1), (15,11), (10,7), (16,12), (17,13), (4,3), (7,5), (18,14), (19,15), (21,17), (20,16), (11,8), (2,2)]⟩,
  ⟨(117589/6400), [(14,10), (9,6), (15,11), (16,12), (3,2), (6,4), (17,13), (21,17), (18,14), (20,16), (19,15), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (2,2), (8,6), (13,10), (5,4)]⟩,
  ⟨(122631/6400), [(10,7), (6,4), (3,2), (11,8), (1,1), (7,5), (12,9), (4,3), (13,10), (8,6), (14,11), (15,12), (2,2), (21,18), (16,13), (5,4), (20,17), (17,14), (19,16), (18,15), (9,7)]⟩,
  ⟨(127673/6400), [(6,4), (11,8), (3,2), (12,9), (7,5), (13,10), (21,18), (14,11), (1,1), (20,17), (15,12), (4,3), (19,16), (16,13), (18,15), (17,14), (8,6), (9,7), (5,4), (2,2), (10,8)]⟩,
  ⟨(26483/1280), [(14,11), (3,2), (18,15), (15,12), (17,14), (16,13), (7,5), (8,6), (4,3), (1,1), (9,7), (5,4), (10,8), (2,2), (11,9), (21,19), (6,5), (12,10), (20,18), (13,11), (19,17)]⟩,
  ⟨(274279/12800), [(8,6), (4,3), (9,7), (21,19), (1,1), (10,8), (20,18), (5,4), (11,9), (19,17), (12,10), (18,16), (2,2), (13,11), (17,15), (14,12), (16,14), (15,13), (6,5), (7,6), (3,3)]⟩,
  ⟨(425293/19200), [(9,7), (19,17), (4,3), (10,8), (18,16), (11,9), (17,15), (1,1), (12,10), (16,14), (13,11), (15,13), (14,12), (5,4), (6,5), (2,2), (7,6), (21,20), (3,3), (8,7), (20,19)]⟩
]
private theorem ramseyMidpoint7Paths2_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (425293/19200) (⟨0, by decide⟩ : Fin 22) (85433/6400)
      ramseyMidpoint7Paths2 = true := by decide +kernel

private def ramseyMidpoint7Paths3 : List (RamseyCell 22) := [
  ⟨(2750353/121600), [(10,8), (17,15), (4,3), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (1,1), (5,4), (6,5), (21,20), (2,2), (7,6), (20,19), (8,7), (3,3), (19,18), (9,8), (18,17)]⟩,
  ⟨(440419/19200), [(12,10), (14,12), (13,11), (4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (2,2), (7,6), (19,18), (8,7), (18,17), (3,3), (9,8), (17,16), (10,9), (16,15), (11,10), (15,14)]⟩,
  ⟨(1190447/51200), [(4,3), (21,20), (5,4), (1,1), (20,19), (6,5), (19,18), (7,6), (2,2), (18,17), (8,7), (17,16), (9,8), (3,3), (16,15), (10,9), (15,14), (11,10), (14,13), (12,11), (13,12)]⟩,
  ⟨(513881/21760), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(1230783/51200), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (15,14), (2,2), (9,8), (14,13), (10,9), (21,21), (13,12), (11,10), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(2655119/108800), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (21,21), (14,13), (9,8), (2,2), (13,12), (10,9), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(1271119/51200), [(16,15), (6,5), (21,21), (15,14), (7,6), (1,1), (14,13), (8,7), (13,12), (9,8), (12,11), (10,9), (20,20), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17), (5,5)]⟩,
  ⟨(2740833/108800), [(6,5), (14,13), (7,6), (20,20), (13,12), (8,7), (12,11), (1,1), (9,8), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (21,22), (5,5), (15,15)]⟩,
  ⟨(262291/10240), [(7,6), (12,11), (8,7), (19,19), (11,10), (9,8), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14), (6,6), (13,13)]⟩,
  ⟨(2826547/108800), [(7,6), (11,10), (8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (4,4), (20,21), (14,14), (5,5), (13,13), (6,6), (19,20), (12,12)]⟩,
  ⟨(1351791/51200), [(21,22), (17,17), (1,1), (16,16), (20,21), (2,2), (15,15), (3,3), (14,14), (19,20), (4,4), (13,13), (5,5), (12,12), (6,6), (11,11), (18,19), (7,7), (10,10), (8,8), (9,9)]⟩,
  ⟨(2912261/108800), [(16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (18,19), (11,11), (6,6), (10,10), (7,7), (9,9), (8,8), (21,23), (17,18)]⟩
]
private theorem ramseyMidpoint7Paths3_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (2912261/108800) (⟨0, by decide⟩ : Fin 22) (425293/19200)
      ramseyMidpoint7Paths3 = true := by decide +kernel

private def ramseyMidpoint7Paths4 : List (RamseyCell 22) := [
  ⟨(1392127/51200), [(20,21), (15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (18,19), (12,12), (4,4), (11,11), (5,5), (10,10), (6,6), (21,23), (9,9), (7,7), (8,8), (17,18), (16,17)]⟩,
  ⟨(177071/6400), [(14,14), (18,19), (1,1), (13,13), (21,23), (2,2), (12,12), (3,3), (11,11), (17,18), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (20,22), (7,7), (16,17), (15,16), (19,21)]⟩,
  ⟨(3479751/121600), [(12,12), (20,22), (1,1), (11,11), (2,2), (10,10), (16,17), (3,3), (9,9), (4,4), (8,8), (5,5), (7,7), (19,21), (6,6), (15,16), (14,15), (18,20), (21,24), (13,14), (17,19)]⟩,
  ⟨(3575549/121600), [(10,10), (1,1), (9,9), (15,16), (2,2), (8,8), (3,3), (7,7), (21,24), (4,4), (6,6), (5,5), (18,20), (14,15), (13,14), (17,19), (20,23), (12,13), (16,18), (11,12), (19,22)]⟩,
  ⟨(503127/16640), [(8,8), (14,15), (1,1), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (20,23), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (18,21), (9,10)]⟩,
  ⟨(2581181/83200), [(6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (9,10), (14,16), (20,24), (17,20), (8,9), (7,8), (13,15)]⟩,
  ⟨(40563/1280), [(4,4), (1,1), (3,3), (2,2), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (8,9), (13,15), (19,23), (16,19), (7,8), (21,26), (6,7), (12,14), (5,6)]⟩,
  ⟨(415397/12800), [(3,3), (1,1), (2,2), (17,20), (14,16), (10,11), (9,10), (19,23), (13,15), (21,26), (16,19), (8,9), (7,8), (12,14), (18,22), (6,7), (15,18), (5,6), (20,25), (11,13), (4,5)]⟩,
  ⟨33, [(16,19), (13,15), (9,10), (8,9), (18,22), (12,14), (20,25), (15,18), (7,8), (6,7), (11,13), (17,21), (5,6), (14,17), (4,5), (19,24), (10,12), (3,4), (21,27), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint7Paths4_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (2912261/108800)
      ramseyMidpoint7Paths4 = true := by decide +kernel

private def ramseyMidpoint7Join0 := ramseyMidpoint7Paths0 ++ ramseyMidpoint7Paths1
private theorem ramseyMidpoint7Join0_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (85433/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Join0 = true := ramseyCellCheck_append ramseyMidpoint7Paths0_checked ramseyMidpoint7Paths1_checked

private def ramseyMidpoint7Join1 := ramseyMidpoint7Paths2 ++ ramseyMidpoint7Paths3
private theorem ramseyMidpoint7Join1_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (2912261/108800) (⟨0, by decide⟩ : Fin 22) (85433/6400)
      ramseyMidpoint7Join1 = true := ramseyCellCheck_append ramseyMidpoint7Paths2_checked ramseyMidpoint7Paths3_checked

private def ramseyMidpoint7Join2 := ramseyMidpoint7Join0 ++ ramseyMidpoint7Join1
private theorem ramseyMidpoint7Join2_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (2912261/108800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Join2 = true := ramseyCellCheck_append ramseyMidpoint7Join0_checked ramseyMidpoint7Join1_checked

private def ramseyMidpoint7Join3 := ramseyMidpoint7Join2 ++ ramseyMidpoint7Paths4
private theorem ramseyMidpoint7Join3_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Join3 = true := ramseyCellCheck_append ramseyMidpoint7Join2_checked ramseyMidpoint7Paths4_checked

private theorem ramseyMidpoint7 : ramseyMaxGap 33 22 (2521/6400) ≤ (5043/640) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint7Join3_checked
  have h := ramseyBound_of_numericCover 33 (2521/6400) (5043/640) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab7 :
    ∀ u ∈ Set.Icc ((1257/3200) : ℝ) (79/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1257/3200) (79/200)
  convert ramseyMidpoint7 using 1 <;> norm_num

private def ramseyMidpoint8Paths0 : List (RamseyCell 22) := [
  ⟨(1937/3200), [(20,5), (15,3), (8,1), (12,2), (7,1), (17,4), (11,2), (19,5), (21,6), (6,1), (14,3), (5,1), (10,2), (4,1), (16,4), (13,3), (3,1), (2,1), (18,5), (9,2), (1,1)]⟩,
  ⟨(32383/25600), [(8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (13,3), (18,5), (20,6), (4,1), (9,2), (3,1), (2,1), (15,4), (1,1), (12,3)]⟩,
  ⟨(52719/25600), [(7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (21,7), (4,1), (17,5), (12,3), (19,6), (3,1), (8,2), (2,1), (14,4), (1,1), (11,3)]⟩,
  ⟨(14611/5120), [(10,2), (21,7), (6,1), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (20,7), (3,1), (16,5), (11,3), (18,6), (2,1), (7,2), (1,1), (13,4)]⟩,
  ⟨(185511/54400), [(6,1), (12,3), (9,2), (5,1), (20,7), (14,4), (4,1), (18,6), (16,5), (8,2), (11,3), (3,1), (2,1), (7,2), (21,8), (13,4), (10,3), (1,1), (19,7), (15,5), (17,6)]⟩,
  ⟨(105519/25600), [(14,4), (18,6), (16,5), (5,1), (11,3), (21,8), (8,2), (4,1), (13,4), (19,7), (3,1), (15,5), (17,6), (7,2), (10,3), (2,1), (1,1), (6,2), (12,4), (20,8), (9,3)]⟩,
  ⟨(309119/67200), [(5,1), (11,3), (19,7), (8,2), (13,4), (4,1), (17,6), (15,5), (10,3), (7,2), (3,1), (20,8), (12,4), (2,1), (18,7), (6,2), (14,5), (16,6), (9,3), (1,1), (21,9)]⟩,
  ⟨(181591/35200), [(8,2), (17,6), (13,4), (15,5), (4,1), (20,8), (10,3), (7,2), (3,1), (18,7), (12,4), (16,6), (2,1), (14,5), (6,2), (21,9), (9,3), (1,1), (19,8), (5,2), (11,4)]⟩,
  ⟨(36123/6400), [(4,1), (10,3), (18,7), (7,2), (21,9), (12,4), (16,6), (14,5), (3,1), (9,3), (6,2), (19,8), (2,1), (11,4), (17,7), (1,1), (13,5), (15,6), (5,2), (8,3), (20,9)]⟩,
  ⟨(158319/25600), [(16,6), (4,1), (12,4), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (11,4), (2,1), (20,9), (15,6), (13,5), (8,3), (5,2), (1,1), (18,8), (21,10), (10,4)]⟩,
  ⟨(7959/1280), [(14,5), (12,4), (4,1), (19,8), (7,2), (3,1), (17,7), (9,3), (20,9), (6,2), (15,6), (11,4), (13,5), (2,1), (18,8), (8,3), (21,10), (5,2), (1,1), (16,7), (10,4)]⟩,
  ⟨(132103/19200), [(4,1), (7,2), (17,7), (20,9), (9,3), (3,1), (15,6), (11,4), (6,2), (13,5), (21,10), (18,8), (2,1), (8,3), (5,2), (16,7), (1,1), (10,4), (14,6), (19,9), (12,5)]⟩
]
private theorem ramseyMidpoint8Paths0_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (132103/19200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Paths0 = true := by decide +kernel

private def ramseyMidpoint8Paths1 : List (RamseyCell 22) := [
  ⟨(44879/6400), [(15,6), (9,3), (13,5), (11,4), (21,10), (3,1), (18,8), (6,2), (2,1), (16,7), (8,3), (19,9), (5,2), (14,6), (10,4), (12,5), (1,1), (17,8), (7,3), (20,10), (4,2)]⟩,
  ⟨(74491/9600), [(21,10), (9,3), (13,5), (18,8), (11,4), (3,1), (6,2), (16,7), (19,9), (8,3), (2,1), (14,6), (10,4), (5,2), (12,5), (20,10), (17,8), (1,1), (7,3), (4,2), (15,7)]⟩,
  ⟨(219327/25600), [(6,2), (3,1), (14,6), (20,10), (8,3), (12,5), (17,8), (10,4), (2,1), (5,2), (21,11), (15,7), (18,9), (7,3), (1,1), (13,6), (9,4), (4,2), (11,5), (19,10), (16,8)]⟩,
  ⟨(89417/9600), [(12,5), (8,3), (3,1), (10,4), (18,9), (15,7), (5,2), (2,1), (13,6), (19,10), (7,3), (11,5), (16,8), (9,4), (1,1), (4,2), (20,11), (14,7), (17,9), (6,3), (21,12)]⟩,
  ⟨(243583/25600), [(18,9), (3,1), (15,7), (19,10), (5,2), (13,6), (2,1), (16,8), (7,3), (11,5), (9,4), (20,11), (4,2), (14,7), (1,1), (17,9), (21,12), (6,3), (12,6), (8,4), (10,5)]⟩,
  ⟨(6481/640), [(3,1), (19,10), (13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (2,1), (9,4), (21,12), (17,9), (14,7), (4,2), (1,1), (12,6), (18,10), (6,3), (10,5), (15,8), (8,4)]⟩,
  ⟨(263919/25600), [(16,8), (20,11), (5,2), (11,5), (21,12), (7,3), (9,4), (17,9), (2,1), (14,7), (18,10), (4,2), (12,6), (1,1), (15,8), (6,3), (10,5), (8,4), (19,11), (3,2), (13,7)]⟩,
  ⟨(731519/67200), [(11,5), (17,9), (5,2), (9,4), (14,7), (7,3), (2,1), (18,10), (12,6), (15,8), (4,2), (19,11), (10,5), (6,3), (1,1), (8,4), (20,12), (16,9), (13,7), (3,2), (21,13)]⟩,
  ⟨(326699/28800), [(9,4), (5,2), (7,3), (18,10), (12,6), (2,1), (15,8), (19,11), (10,5), (4,2), (20,12), (8,4), (6,3), (16,9), (13,7), (1,1), (21,13), (17,10), (11,6), (3,2), (14,8)]⟩,
  ⟨(304591/25600), [(12,6), (20,12), (21,13), (2,1), (16,9), (10,5), (13,7), (4,2), (8,4), (6,3), (17,10), (1,1), (11,6), (14,8), (18,11), (3,2), (9,5), (19,12), (5,3), (7,4), (15,9)]⟩,
  ⟨(72887/5760), [(10,5), (13,7), (2,1), (17,10), (8,4), (4,2), (6,3), (18,11), (14,8), (11,6), (19,12), (1,1), (9,5), (15,9), (20,13), (3,2), (7,4), (12,7), (5,3), (21,14), (16,10)]⟩,
  ⟨(42573/3200), [(18,11), (8,4), (2,1), (14,8), (6,3), (19,12), (4,2), (11,6), (20,13), (15,9), (21,14), (9,5), (12,7), (1,1), (16,10), (7,4), (3,2), (5,3), (17,11), (13,8), (10,6)]⟩
]
private theorem ramseyMidpoint8Paths1_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (42573/3200) (⟨0, by decide⟩ : Fin 22) (132103/19200)
      ramseyMidpoint8Paths1 = true := by decide +kernel

private def ramseyMidpoint8Paths2 : List (RamseyCell 22) := [
  ⟨(88923/6400), [(11,6), (21,14), (6,3), (15,9), (2,1), (4,2), (9,5), (12,7), (16,10), (17,11), (7,4), (1,1), (13,8), (5,3), (3,2), (10,6), (18,12), (19,13), (14,9), (8,5), (20,14)]⟩,
  ⟨(94399/6400), [(12,7), (4,2), (2,1), (9,5), (17,11), (18,12), (13,8), (7,4), (19,13), (10,6), (20,14), (5,3), (14,9), (21,15), (1,1), (3,2), (8,5), (11,7), (15,10), (16,11), (6,4)]⟩,
  ⟨(441089/28800), [(2,1), (19,13), (13,8), (20,14), (21,15), (7,4), (10,6), (14,9), (5,3), (15,10), (3,2), (1,1), (11,7), (8,5), (16,11), (17,12), (12,8), (6,4), (9,6), (18,13), (4,3)]⟩,
  ⟨(463967/28800), [(2,1), (10,6), (7,4), (15,10), (11,7), (5,3), (16,11), (8,5), (17,12), (3,2), (1,1), (18,13), (12,8), (19,14), (20,15), (6,4), (21,16), (9,6), (13,9), (4,3), (14,10)]⟩,
  ⟨(97369/5760), [(17,12), (11,7), (18,13), (19,14), (5,3), (20,15), (21,16), (8,5), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (10,7), (4,3), (15,11), (7,5), (16,12), (2,2)]⟩,
  ⟨(56067/3200), [(12,8), (8,5), (5,3), (13,9), (3,2), (9,6), (14,10), (6,4), (1,1), (15,11), (10,7), (16,12), (17,13), (4,3), (7,5), (18,14), (19,15), (21,17), (20,16), (11,8), (2,2)]⟩,
  ⟨(45899/2560), [(13,9), (5,3), (14,10), (9,6), (15,11), (3,2), (6,4), (16,12), (17,13), (1,1), (10,7), (21,17), (18,14), (20,16), (19,15), (11,8), (4,3), (7,5), (12,9), (2,2), (8,6)]⟩,
  ⟨(178333/9600), [(9,6), (21,17), (16,12), (20,16), (17,13), (19,15), (18,14), (3,2), (6,4), (10,7), (11,8), (1,1), (7,5), (4,3), (12,9), (13,10), (8,6), (2,2), (14,11), (5,4), (15,12)]⟩,
  ⟨(185959/9600), [(6,4), (3,2), (11,8), (12,9), (7,5), (1,1), (13,10), (21,18), (4,3), (14,11), (20,17), (15,12), (8,6), (19,16), (16,13), (18,15), (17,14), (2,2), (5,4), (9,7), (10,8)]⟩,
  ⟨(38717/1920), [(3,2), (12,9), (21,18), (13,10), (7,5), (20,17), (14,11), (19,16), (15,12), (18,15), (16,13), (1,1), (17,14), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9), (6,5)]⟩,
  ⟨(536127/25600), [(3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (21,19), (5,4), (11,9), (20,18), (2,2), (12,10), (19,17), (6,5), (13,11), (18,16), (14,12), (17,15), (15,13), (16,14)]⟩,
  ⟨(83447/3840), [(8,6), (4,3), (21,19), (9,7), (1,1), (20,18), (10,8), (5,4), (19,17), (11,9), (18,16), (12,10), (17,15), (13,11), (2,2), (16,14), (14,12), (15,13), (6,5), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint8Paths2_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (83447/3840) (⟨0, by decide⟩ : Fin 22) (42573/3200)
      ramseyMidpoint8Paths2 = true := by decide +kernel

private def ramseyMidpoint8Paths3 : List (RamseyCell 22) := [
  ⟨(502499/22400), [(19,17), (9,7), (4,3), (18,16), (10,8), (17,15), (11,9), (16,14), (12,10), (1,1), (15,13), (13,11), (14,12), (5,4), (6,5), (2,2), (21,20), (7,6), (3,3), (20,19), (8,7)]⟩,
  ⟨(658357/28800), [(11,9), (15,13), (12,10), (14,12), (13,11), (4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (2,2), (7,6), (19,18), (8,7), (18,17), (3,3), (9,8), (17,16), (10,9), (16,15)]⟩,
  ⟨(592847/25600), [(4,3), (21,20), (5,4), (1,1), (20,19), (6,5), (19,18), (2,2), (7,6), (18,17), (8,7), (17,16), (9,8), (3,3), (16,15), (10,9), (15,14), (11,10), (14,13), (12,11), (13,12)]⟩,
  ⟨(255971/10880), [(20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(613183/25600), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (15,14), (2,2), (9,8), (14,13), (21,21), (10,9), (13,12), (11,10), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(1323069/54400), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (8,7), (21,21), (14,13), (9,8), (2,2), (13,12), (10,9), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(633519/25600), [(5,4), (16,15), (6,5), (21,21), (15,14), (7,6), (1,1), (14,13), (8,7), (13,12), (9,8), (12,11), (10,9), (20,20), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17)]⟩,
  ⟨(1366283/54400), [(6,5), (14,13), (20,20), (7,6), (13,12), (8,7), (12,11), (1,1), (9,8), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (16,16), (21,22), (5,5), (15,15)]⟩,
  ⟨(130771/5120), [(7,6), (12,11), (19,19), (8,7), (11,10), (9,8), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (20,21), (5,5), (14,14), (6,6), (13,13)]⟩,
  ⟨(1409497/54400), [(7,6), (11,10), (8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (4,4), (20,21), (14,14), (5,5), (13,13), (6,6), (19,20), (12,12)]⟩,
  ⟨(674191/25600), [(21,22), (17,17), (1,1), (16,16), (20,21), (2,2), (15,15), (3,3), (14,14), (19,20), (4,4), (13,13), (5,5), (12,12), (6,6), (11,11), (18,19), (7,7), (10,10), (8,8), (9,9)]⟩,
  ⟨(1452711/54400), [(16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (18,19), (11,11), (6,6), (10,10), (7,7), (9,9), (8,8), (21,23), (17,18)]⟩
]
private theorem ramseyMidpoint8Paths3_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (1452711/54400) (⟨0, by decide⟩ : Fin 22) (83447/3840)
      ramseyMidpoint8Paths3 = true := by decide +kernel

private def ramseyMidpoint8Paths4 : List (RamseyCell 22) := [
  ⟨(694527/25600), [(20,21), (15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (18,19), (12,12), (4,4), (11,11), (5,5), (10,10), (6,6), (21,23), (9,9), (7,7), (8,8), (17,18), (16,17)]⟩,
  ⟨(1677999/60800), [(14,14), (18,19), (1,1), (13,13), (21,23), (2,2), (12,12), (3,3), (17,18), (11,11), (4,4), (10,10), (5,5), (9,9), (20,22), (6,6), (8,8), (7,7), (16,17), (15,16), (19,21)]⟩,
  ⟨(1735301/60800), [(12,12), (20,22), (1,1), (11,11), (16,17), (2,2), (10,10), (3,3), (9,9), (4,4), (8,8), (19,21), (5,5), (7,7), (6,6), (15,16), (14,15), (18,20), (21,24), (13,14), (17,19)]⟩,
  ⟨(1032639/35200), [(19,21), (10,10), (1,1), (9,9), (15,16), (2,2), (8,8), (3,3), (7,7), (4,4), (21,24), (6,6), (5,5), (18,20), (14,15), (13,14), (17,19), (20,23), (12,13), (16,18), (11,12)]⟩,
  ⟨(251077/8320), [(8,8), (14,15), (1,1), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (20,23), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (18,21), (9,10)]⟩,
  ⟨(99091/3200), [(6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (9,10), (14,16), (20,24), (17,20), (8,9), (7,8), (13,15)]⟩,
  ⟨(60659/1920), [(4,4), (1,1), (3,3), (2,2), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (8,9), (13,15), (19,23), (16,19), (7,8), (21,26), (6,7), (12,14), (5,6)]⟩,
  ⟨(621391/19200), [(3,3), (1,1), (2,2), (17,20), (14,16), (10,11), (9,10), (19,23), (13,15), (21,26), (16,19), (8,9), (7,8), (12,14), (18,22), (6,7), (15,18), (5,6), (20,25), (11,13), (4,5)]⟩,
  ⟨(2003803/60800), [(1,1), (16,19), (13,15), (9,10), (8,9), (18,22), (12,14), (20,25), (15,18), (7,8), (6,7), (11,13), (17,21), (5,6), (14,17), (4,5), (19,24), (3,4), (10,12), (21,27), (2,3)]⟩,
  ⟨33, [(13,15), (9,10), (18,22), (8,9), (20,25), (12,14), (15,18), (7,8), (6,7), (11,13), (17,21), (14,17), (5,6), (19,24), (21,27), (4,5), (10,12), (3,4), (2,3), (1,2), (16,20)]⟩
]
private theorem ramseyMidpoint8Paths4_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (1452711/54400)
      ramseyMidpoint8Paths4 = true := by decide +kernel

private def ramseyMidpoint8Join0 := ramseyMidpoint8Paths0 ++ ramseyMidpoint8Paths1
private theorem ramseyMidpoint8Join0_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (42573/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Join0 = true := ramseyCellCheck_append ramseyMidpoint8Paths0_checked ramseyMidpoint8Paths1_checked

private def ramseyMidpoint8Join1 := ramseyMidpoint8Paths2 ++ ramseyMidpoint8Paths3
private theorem ramseyMidpoint8Join1_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (1452711/54400) (⟨0, by decide⟩ : Fin 22) (42573/3200)
      ramseyMidpoint8Join1 = true := ramseyCellCheck_append ramseyMidpoint8Paths2_checked ramseyMidpoint8Paths3_checked

private def ramseyMidpoint8Join2 := ramseyMidpoint8Join0 ++ ramseyMidpoint8Join1
private theorem ramseyMidpoint8Join2_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (1452711/54400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Join2 = true := ramseyCellCheck_append ramseyMidpoint8Join0_checked ramseyMidpoint8Join1_checked

private def ramseyMidpoint8Join3 := ramseyMidpoint8Join2 ++ ramseyMidpoint8Paths4
private theorem ramseyMidpoint8Join3_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Join3 = true := ramseyCellCheck_append ramseyMidpoint8Join2_checked ramseyMidpoint8Paths4_checked

private theorem ramseyMidpoint8 : ramseyMaxGap 33 22 (1271/3200) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint8Join3_checked
  have h := ramseyBound_of_numericCover 33 (1271/3200) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab8 :
    ∀ u ∈ Set.Icc ((79/200) : ℝ) (639/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (79/200) (639/1600)
  convert ramseyMidpoint8 using 1 <;> norm_num

private def ramseyMidpoint9Paths0 : List (RamseyCell 22) := [
  ⟨(1671/3200), [(20,5), (15,3), (8,1), (12,2), (7,1), (17,4), (11,2), (19,5), (21,6), (6,1), (14,3), (5,1), (10,2), (4,1), (16,4), (13,3), (3,1), (2,1), (18,5), (9,2), (1,1)]⟩,
  ⟨(3043/2560), [(8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (18,5), (20,6), (13,3), (4,1), (9,2), (3,1), (15,4), (2,1), (12,3), (1,1)]⟩,
  ⟨(5099/2560), [(7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (21,7), (4,1), (17,5), (19,6), (12,3), (3,1), (8,2), (2,1), (14,4), (1,1), (11,3)]⟩,
  ⟨(1431/512), [(10,2), (21,7), (6,1), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (20,7), (3,1), (16,5), (18,6), (11,3), (2,1), (7,2), (1,1), (13,4)]⟩,
  ⟨(3655/1024), [(6,1), (12,3), (9,2), (5,1), (20,7), (14,4), (18,6), (16,5), (4,1), (8,2), (11,3), (3,1), (21,8), (13,4), (7,2), (2,1), (19,7), (10,3), (15,5), (17,6), (1,1)]⟩,
  ⟨(22387/5120), [(5,1), (21,8), (11,3), (8,2), (4,1), (19,7), (13,4), (17,6), (15,5), (3,1), (7,2), (10,3), (2,1), (20,8), (12,4), (6,2), (1,1), (18,7), (9,3), (14,5), (16,6)]⟩,
  ⟨(48721/9600), [(5,1), (8,2), (17,6), (13,4), (15,5), (4,1), (20,8), (10,3), (7,2), (3,1), (18,7), (12,4), (16,6), (14,5), (2,1), (21,9), (6,2), (9,3), (1,1), (19,8), (11,4)]⟩,
  ⟨(35563/6400), [(4,1), (10,3), (18,7), (7,2), (21,9), (12,4), (16,6), (14,5), (3,1), (9,3), (6,2), (19,8), (2,1), (11,4), (17,7), (1,1), (13,5), (15,6), (5,2), (8,3), (20,9)]⟩,
  ⟨(31171/5120), [(16,6), (4,1), (12,4), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (11,4), (20,9), (15,6), (2,1), (13,5), (8,3), (5,2), (1,1), (18,8), (21,10), (10,4)]⟩,
  ⟨(26219/3840), [(4,1), (7,2), (17,7), (20,9), (9,3), (3,1), (15,6), (11,4), (6,2), (13,5), (21,10), (18,8), (2,1), (8,3), (5,2), (16,7), (1,1), (10,4), (14,6), (19,9), (12,5)]⟩,
  ⟨(8931/1280), [(15,6), (9,3), (13,5), (11,4), (21,10), (3,1), (18,8), (6,2), (2,1), (16,7), (8,3), (19,9), (5,2), (14,6), (10,4), (12,5), (1,1), (17,8), (7,3), (20,10), (4,2)]⟩,
  ⟨(73861/9600), [(21,10), (9,3), (13,5), (18,8), (11,4), (3,1), (6,2), (16,7), (19,9), (8,3), (2,1), (14,6), (10,4), (5,2), (12,5), (20,10), (17,8), (1,1), (7,3), (4,2), (15,7)]⟩
]
private theorem ramseyMidpoint9Paths0_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (73861/9600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Paths0 = true := by decide +kernel

private def ramseyMidpoint9Paths1 : List (RamseyCell 22) := [
  ⟨(43507/5120), [(6,2), (3,1), (14,6), (20,10), (8,3), (12,5), (17,8), (10,4), (2,1), (5,2), (21,11), (15,7), (18,9), (7,3), (1,1), (13,6), (9,4), (4,2), (11,5), (19,10), (16,8)]⟩,
  ⟨(29583/3200), [(21,11), (12,5), (8,3), (3,1), (10,4), (18,9), (15,7), (5,2), (2,1), (13,6), (19,10), (7,3), (11,5), (16,8), (9,4), (1,1), (4,2), (20,11), (14,7), (17,9), (6,3)]⟩,
  ⟨(94981/9600), [(3,1), (19,10), (13,6), (5,2), (16,8), (11,5), (2,1), (20,11), (7,3), (9,4), (14,7), (21,12), (17,9), (4,2), (1,1), (12,6), (6,3), (18,10), (10,5), (8,4), (15,8)]⟩,
  ⟨(32153/3200), [(3,1), (19,10), (13,6), (16,8), (5,2), (20,11), (11,5), (7,3), (2,1), (9,4), (21,12), (17,9), (14,7), (4,2), (1,1), (12,6), (18,10), (6,3), (10,5), (15,8), (8,4)]⟩,
  ⟨(115679/10880), [(11,5), (21,12), (5,2), (17,9), (9,4), (7,3), (14,7), (2,1), (18,10), (12,6), (4,2), (15,8), (10,5), (1,1), (6,3), (19,11), (8,4), (13,7), (16,9), (20,12), (3,2)]⟩,
  ⟨(64609/5760), [(9,4), (5,2), (7,3), (18,10), (12,6), (2,1), (15,8), (19,11), (10,5), (4,2), (20,12), (8,4), (6,3), (16,9), (13,7), (1,1), (21,13), (17,10), (11,6), (3,2), (14,8)]⟩,
  ⟨(12103/1024), [(12,6), (20,12), (21,13), (2,1), (16,9), (10,5), (13,7), (4,2), (8,4), (6,3), (17,10), (1,1), (11,6), (14,8), (18,11), (3,2), (9,5), (19,12), (5,3), (7,4), (15,9)]⟩,
  ⟨(72383/5760), [(10,5), (13,7), (2,1), (17,10), (8,4), (4,2), (6,3), (18,11), (14,8), (11,6), (19,12), (1,1), (9,5), (15,9), (20,13), (3,2), (7,4), (12,7), (5,3), (21,14), (16,10)]⟩,
  ⟨(77009/5760), [(8,4), (14,8), (19,12), (2,1), (11,6), (6,3), (4,2), (20,13), (21,14), (15,9), (9,5), (12,7), (16,10), (1,1), (7,4), (3,2), (5,3), (17,11), (13,8), (10,6), (18,12)]⟩,
  ⟨(1815/128), [(6,3), (2,1), (4,2), (16,10), (12,7), (9,5), (17,11), (7,4), (13,8), (18,12), (1,1), (10,6), (5,3), (3,2), (19,13), (14,9), (20,14), (21,15), (8,5), (11,7), (15,10)]⟩,
  ⟨(9589/640), [(4,2), (9,5), (2,1), (18,12), (13,8), (19,13), (20,14), (7,4), (10,6), (21,15), (14,9), (5,3), (1,1), (3,2), (15,10), (11,7), (8,5), (16,11), (6,4), (12,8), (17,12)]⟩,
  ⟨(50703/3200), [(2,1), (14,9), (10,6), (7,4), (15,10), (5,3), (11,7), (16,11), (8,5), (3,2), (1,1), (17,12), (12,8), (18,13), (19,14), (6,4), (20,15), (9,6), (21,16), (13,9), (4,3)]⟩
]
private theorem ramseyMidpoint9Paths1_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (50703/3200) (⟨0, by decide⟩ : Fin 22) (73861/9600)
      ramseyMidpoint9Paths1 = true := by decide +kernel

private def ramseyMidpoint9Paths2 : List (RamseyCell 22) := [
  ⟨(53273/3200), [(16,11), (11,7), (17,12), (18,13), (5,3), (19,14), (8,5), (20,15), (21,16), (12,8), (3,2), (1,1), (13,9), (9,6), (6,4), (14,10), (4,3), (10,7), (15,11), (7,5), (2,2)]⟩,
  ⟨(55843/3200), [(12,8), (8,5), (5,3), (13,9), (3,2), (9,6), (14,10), (6,4), (1,1), (15,11), (10,7), (16,12), (17,13), (4,3), (18,14), (7,5), (21,17), (19,15), (20,16), (11,8), (2,2)]⟩,
  ⟨(45563/2560), [(13,9), (5,3), (14,10), (9,6), (15,11), (3,2), (6,4), (16,12), (17,13), (1,1), (10,7), (21,17), (18,14), (20,16), (19,15), (11,8), (4,3), (7,5), (12,9), (2,2), (8,6)]⟩,
  ⟨(106243/5760), [(15,11), (9,6), (16,12), (21,17), (17,13), (20,16), (18,14), (3,2), (19,15), (6,4), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (13,10), (2,2), (8,6), (5,4), (14,11)]⟩,
  ⟨(110869/5760), [(10,7), (6,4), (3,2), (11,8), (12,9), (1,1), (7,5), (4,3), (13,10), (14,11), (8,6), (21,18), (15,12), (20,17), (16,13), (19,16), (17,14), (2,2), (18,15), (5,4), (9,7)]⟩,
  ⟨(33425/1664), [(6,4), (3,2), (12,9), (21,18), (13,10), (7,5), (20,17), (14,11), (19,16), (15,12), (18,15), (16,13), (1,1), (17,14), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9)]⟩,
  ⟨(106867/5120), [(3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (21,19), (5,4), (11,9), (20,18), (2,2), (12,10), (19,17), (6,5), (13,11), (18,16), (14,12), (17,15), (15,13), (16,14)]⟩,
  ⟨(82943/3840), [(8,6), (4,3), (21,19), (9,7), (1,1), (20,18), (10,8), (5,4), (19,17), (11,9), (18,16), (12,10), (17,15), (13,11), (2,2), (16,14), (14,12), (15,13), (6,5), (7,6), (3,3)]⟩,
  ⟨(126491/5760), [(9,7), (19,17), (4,3), (10,8), (18,16), (11,9), (17,15), (1,1), (12,10), (16,14), (13,11), (15,13), (14,12), (5,4), (6,5), (2,2), (7,6), (21,20), (3,3), (8,7), (20,19)]⟩,
  ⟨(86027/3840), [(10,8), (17,15), (4,3), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (1,1), (5,4), (6,5), (21,20), (2,2), (7,6), (20,19), (8,7), (19,18), (3,3), (9,8), (18,17)]⟩,
  ⟨(131117/5760), [(11,9), (15,13), (12,10), (14,12), (13,11), (4,3), (5,4), (21,20), (1,1), (6,5), (20,19), (2,2), (7,6), (19,18), (8,7), (18,17), (3,3), (9,8), (17,16), (10,9), (16,15)]⟩,
  ⟨(117987/5120), [(4,3), (21,20), (5,4), (1,1), (20,19), (6,5), (19,18), (2,2), (7,6), (18,17), (8,7), (17,16), (9,8), (3,3), (16,15), (10,9), (15,14), (11,10), (14,13), (12,11), (13,12)]⟩
]
private theorem ramseyMidpoint9Paths2_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (117987/5120) (⟨0, by decide⟩ : Fin 22) (50703/3200)
      ramseyMidpoint9Paths2 = true := by decide +kernel

private def ramseyMidpoint9Paths3 : List (RamseyCell 22) := [
  ⟨(254781/10880), [(20,19), (5,4), (19,18), (1,1), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (10,9), (3,3), (14,13), (11,10), (13,12), (12,11), (21,21), (4,4)]⟩,
  ⟨(122099/5120), [(5,4), (18,17), (6,5), (1,1), (17,16), (7,6), (16,15), (8,7), (2,2), (15,14), (9,8), (14,13), (21,21), (10,9), (13,12), (11,10), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(263519/10880), [(5,4), (17,16), (6,5), (1,1), (16,15), (7,6), (15,14), (21,21), (8,7), (14,13), (9,8), (2,2), (13,12), (10,9), (12,11), (11,10), (20,20), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(126211/5120), [(5,4), (16,15), (6,5), (21,21), (15,14), (1,1), (7,6), (14,13), (8,7), (13,12), (9,8), (12,11), (10,9), (20,20), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17)]⟩,
  ⟨(272257/10880), [(6,5), (14,13), (20,20), (7,6), (13,12), (8,7), (1,1), (12,11), (9,8), (11,10), (10,9), (19,19), (2,2), (18,18), (3,3), (17,17), (4,4), (21,22), (16,16), (5,5), (15,15)]⟩,
  ⟨(130323/5120), [(6,5), (13,12), (7,6), (12,11), (8,7), (11,10), (9,8), (19,19), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14)]⟩,
  ⟨(56199/2176), [(7,6), (11,10), (8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (2,2), (21,22), (16,16), (3,3), (15,15), (20,21), (4,4), (14,14), (5,5), (13,13), (6,6), (19,20), (12,12)]⟩,
  ⟨(26887/1024), [(21,22), (17,17), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (19,20), (4,4), (13,13), (5,5), (12,12), (6,6), (11,11), (18,19), (7,7), (10,10), (8,8), (9,9)]⟩,
  ⟨(289733/10880), [(16,16), (1,1), (20,21), (15,15), (2,2), (14,14), (3,3), (19,20), (13,13), (4,4), (12,12), (5,5), (18,19), (11,11), (6,6), (10,10), (7,7), (9,9), (8,8), (21,23), (17,18)]⟩,
  ⟨(138547/5120), [(20,21), (15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (18,19), (12,12), (4,4), (11,11), (5,5), (21,23), (10,10), (6,6), (9,9), (7,7), (8,8), (17,18), (16,17)]⟩,
  ⟨(334589/12160), [(14,14), (18,19), (1,1), (13,13), (21,23), (2,2), (12,12), (3,3), (17,18), (11,11), (4,4), (10,10), (5,5), (9,9), (20,22), (6,6), (8,8), (7,7), (16,17), (15,16), (19,21)]⟩,
  ⟨(21523/768), [(13,13), (1,1), (12,12), (17,18), (2,2), (11,11), (20,22), (3,3), (10,10), (4,4), (16,17), (9,9), (5,5), (8,8), (6,6), (7,7), (19,21), (15,16), (14,15), (18,20), (21,24)]⟩
]
private theorem ramseyMidpoint9Paths3_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (21523/768) (⟨0, by decide⟩ : Fin 22) (117987/5120)
      ramseyMidpoint9Paths3 = true := by decide +kernel

private def ramseyMidpoint9Paths4 : List (RamseyCell 22) := [
  ⟨(73131/2560), [(20,22), (11,11), (1,1), (16,17), (10,10), (2,2), (9,9), (3,3), (19,21), (8,8), (4,4), (7,7), (5,5), (6,6), (15,16), (14,15), (18,20), (21,24), (13,14), (17,19), (12,13)]⟩,
  ⟨(206189/7040), [(19,21), (10,10), (1,1), (9,9), (15,16), (2,2), (8,8), (3,3), (21,24), (7,7), (4,4), (6,6), (5,5), (18,20), (14,15), (13,14), (17,19), (20,23), (12,13), (16,18), (11,12)]⟩,
  ⟨(77243/2560), [(8,8), (1,1), (14,15), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (20,23), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (15,17), (21,25), (18,21), (9,10)]⟩,
  ⟨(98643/3200), [(6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (9,10), (14,16), (20,24), (17,20), (8,9), (7,8), (13,15)]⟩,
  ⟨(302161/9600), [(4,4), (1,1), (3,3), (2,2), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (8,9), (13,15), (19,23), (16,19), (7,8), (21,26), (6,7), (12,14), (5,6)]⟩,
  ⟨(164339/5120), [(3,3), (1,1), (2,2), (17,20), (14,16), (10,11), (9,10), (19,23), (13,15), (21,26), (16,19), (8,9), (7,8), (12,14), (18,22), (6,7), (15,18), (5,6), (20,25), (4,5), (11,13)]⟩,
  ⟨(104701/3200), [(1,1), (21,26), (16,19), (9,10), (13,15), (8,9), (18,22), (12,14), (20,25), (7,8), (15,18), (6,7), (11,13), (5,6), (17,21), (14,17), (4,5), (3,4), (19,24), (10,12), (2,3)]⟩,
  ⟨33, [(1,1), (16,19), (13,15), (9,10), (18,22), (8,9), (20,25), (12,14), (15,18), (7,8), (6,7), (11,13), (17,21), (5,6), (14,17), (4,5), (19,24), (21,27), (10,12), (3,4), (2,3)]⟩
]
private theorem ramseyMidpoint9Paths4_checked :
    ramseyCellCheck 33 (257/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (21523/768)
      ramseyMidpoint9Paths4 = true := by decide +kernel

private def ramseyMidpoint9Join0 := ramseyMidpoint9Paths0 ++ ramseyMidpoint9Paths1
private theorem ramseyMidpoint9Join0_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (50703/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Join0 = true := ramseyCellCheck_append ramseyMidpoint9Paths0_checked ramseyMidpoint9Paths1_checked

private def ramseyMidpoint9Join1 := ramseyMidpoint9Paths2 ++ ramseyMidpoint9Paths3
private theorem ramseyMidpoint9Join1_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (21523/768) (⟨0, by decide⟩ : Fin 22) (50703/3200)
      ramseyMidpoint9Join1 = true := ramseyCellCheck_append ramseyMidpoint9Paths2_checked ramseyMidpoint9Paths3_checked

private def ramseyMidpoint9Join2 := ramseyMidpoint9Join0 ++ ramseyMidpoint9Join1
private theorem ramseyMidpoint9Join2_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (21523/768) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Join2 = true := ramseyCellCheck_append ramseyMidpoint9Join0_checked ramseyMidpoint9Join1_checked

private def ramseyMidpoint9Join3 := ramseyMidpoint9Join2 ++ ramseyMidpoint9Paths4
private theorem ramseyMidpoint9Join3_checked :
    ramseyCellCheck 33 (257/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Join3 = true := ramseyCellCheck_append ramseyMidpoint9Join2_checked ramseyMidpoint9Paths4_checked

private theorem ramseyMidpoint9 : ramseyMaxGap 33 22 (257/640) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint9Join3_checked
  have h := ramseyBound_of_numericCover 33 (257/640) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab9 :
    ∀ u ∈ Set.Icc ((639/1600) : ℝ) (323/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (639/1600) (323/800)
  convert ramseyMidpoint9 using 1 <;> norm_num

private def ramseyMidpoint10Paths0 : List (RamseyCell 22) := [
  ⟨(20707/27200), [(15,3), (12,2), (8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (5,1), (16,4), (10,2), (4,1), (13,3), (18,5), (20,6), (3,1), (9,2), (2,1), (1,1)]⟩,
  ⟨(1977/1600), [(19,5), (14,3), (11,2), (7,1), (6,1), (16,4), (10,2), (18,5), (20,6), (13,3), (5,1), (4,1), (9,2), (15,4), (3,1), (12,3), (2,1), (17,5), (1,1), (21,7), (8,2)]⟩,
  ⟨(5861/3200), [(11,2), (7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (9,2), (21,7), (4,1), (17,5), (19,6), (12,3), (3,1), (8,2), (2,1), (1,1), (14,4)]⟩,
  ⟨(8473/3200), [(13,3), (10,2), (21,7), (6,1), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (8,2), (20,7), (3,1), (16,5), (18,6), (11,3), (2,1), (7,2), (1,1)]⟩,
  ⟨(43983/12800), [(6,1), (12,3), (9,2), (5,1), (20,7), (14,4), (18,6), (16,5), (4,1), (8,2), (11,3), (3,1), (21,8), (13,4), (7,2), (2,1), (19,7), (10,3), (15,5), (17,6), (1,1)]⟩,
  ⟨(12733/3200), [(9,2), (18,6), (14,4), (16,5), (5,1), (21,8), (11,3), (8,2), (4,1), (19,7), (13,4), (3,1), (17,6), (15,5), (7,2), (10,3), (2,1), (1,1), (6,2), (20,8), (12,4)]⟩,
  ⟨(48819/11200), [(5,1), (11,3), (19,7), (8,2), (13,4), (17,6), (4,1), (15,5), (10,3), (7,2), (3,1), (20,8), (12,4), (2,1), (18,7), (6,2), (14,5), (16,6), (9,3), (1,1), (21,9)]⟩,
  ⟨(16309/3200), [(17,6), (13,4), (8,2), (15,5), (20,8), (4,1), (10,3), (7,2), (18,7), (3,1), (12,4), (16,6), (21,9), (14,5), (2,1), (6,2), (9,3), (1,1), (19,8), (11,4), (5,2)]⟩,
  ⟨(18921/3200), [(18,7), (21,9), (10,3), (4,1), (16,6), (12,4), (7,2), (14,5), (19,8), (3,1), (9,3), (6,2), (17,7), (2,1), (11,4), (15,6), (20,9), (13,5), (1,1), (5,2), (8,3)]⟩,
  ⟨(3871/640), [(14,5), (12,4), (4,1), (19,8), (7,2), (3,1), (17,7), (9,3), (20,9), (6,2), (15,6), (11,4), (13,5), (2,1), (18,8), (8,3), (21,10), (5,2), (1,1), (16,7), (10,4)]⟩,
  ⟨(21533/3200), [(4,1), (7,2), (17,7), (20,9), (9,3), (3,1), (15,6), (11,4), (6,2), (13,5), (21,10), (18,8), (2,1), (8,3), (5,2), (16,7), (1,1), (10,4), (14,6), (19,9), (12,5)]⟩,
  ⟨(21967/3200), [(15,6), (9,3), (13,5), (11,4), (21,10), (3,1), (18,8), (6,2), (2,1), (16,7), (8,3), (19,9), (5,2), (14,6), (10,4), (12,5), (1,1), (17,8), (7,3), (20,10), (4,2)]⟩
]
private theorem ramseyMidpoint10Paths0_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (21967/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Paths0 = true := by decide +kernel

private def ramseyMidpoint10Paths1 : List (RamseyCell 22) := [
  ⟨(96783/12800), [(21,10), (9,3), (13,5), (18,8), (11,4), (3,1), (6,2), (16,7), (19,9), (8,3), (2,1), (14,6), (10,4), (5,2), (12,5), (20,10), (17,8), (1,1), (7,3), (4,2), (15,7)]⟩,
  ⟨(107231/12800), [(6,2), (3,1), (14,6), (20,10), (8,3), (12,5), (17,8), (10,4), (2,1), (5,2), (21,11), (15,7), (18,9), (7,3), (1,1), (13,6), (9,4), (4,2), (11,5), (19,10), (16,8)]⟩,
  ⟨(14543/1600), [(21,11), (12,5), (3,1), (8,3), (10,4), (18,9), (15,7), (5,2), (2,1), (13,6), (19,10), (7,3), (11,5), (16,8), (9,4), (1,1), (4,2), (20,11), (14,7), (17,9), (6,3)]⟩,
  ⟨(118239/12800), [(8,3), (10,4), (18,9), (3,1), (15,7), (19,10), (5,2), (13,6), (2,1), (16,8), (7,3), (11,5), (9,4), (20,11), (4,2), (1,1), (14,7), (17,9), (21,12), (6,3), (12,6)]⟩,
  ⟨(15849/1600), [(3,1), (19,10), (13,6), (16,8), (5,2), (20,11), (11,5), (2,1), (7,3), (9,4), (21,12), (17,9), (14,7), (4,2), (1,1), (12,6), (18,10), (6,3), (10,5), (15,8), (8,4)]⟩,
  ⟨(128687/12800), [(13,6), (16,8), (20,11), (5,2), (11,5), (21,12), (7,3), (9,4), (17,9), (2,1), (14,7), (18,10), (4,2), (12,6), (1,1), (15,8), (6,3), (10,5), (8,4), (19,11), (3,2)]⟩,
  ⟨(17263/1600), [(11,5), (17,9), (5,2), (9,4), (14,7), (7,3), (2,1), (18,10), (12,6), (15,8), (4,2), (19,11), (10,5), (6,3), (1,1), (8,4), (20,12), (16,9), (13,7), (21,13), (3,2)]⟩,
  ⟨(63061/5440), [(7,3), (19,11), (15,8), (12,6), (20,12), (2,1), (10,5), (16,9), (21,13), (4,2), (8,4), (13,7), (6,3), (1,1), (17,10), (11,6), (14,8), (3,2), (18,11), (9,5), (5,3)]⟩,
  ⟨(39133/3200), [(21,13), (16,9), (10,5), (2,1), (13,7), (17,10), (8,4), (4,2), (6,3), (18,11), (14,8), (11,6), (1,1), (19,12), (9,5), (3,2), (15,9), (7,4), (20,13), (5,3), (12,7)]⟩,
  ⟨(12127/960), [(13,7), (17,10), (8,4), (2,1), (18,11), (6,3), (4,2), (14,8), (11,6), (19,12), (20,13), (15,9), (9,5), (1,1), (21,14), (12,7), (7,4), (3,2), (5,3), (16,10), (10,6)]⟩,
  ⟨(359709/27200), [(8,4), (14,8), (19,12), (2,1), (6,3), (11,6), (4,2), (20,13), (21,14), (15,9), (9,5), (12,7), (1,1), (16,10), (7,4), (3,2), (5,3), (17,11), (13,8), (10,6), (18,12)]⟩,
  ⟨(291983/20800), [(15,9), (6,3), (2,1), (4,2), (16,10), (12,7), (9,5), (17,11), (7,4), (13,8), (1,1), (18,12), (5,3), (3,2), (10,6), (19,13), (14,9), (20,14), (21,15), (8,5), (11,7)]⟩
]
private theorem ramseyMidpoint10Paths1_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (291983/20800) (⟨0, by decide⟩ : Fin 22) (21967/3200)
      ramseyMidpoint10Paths1 = true := by decide +kernel

private def ramseyMidpoint10Paths2 : List (RamseyCell 22) := [
  ⟨(308961/20800), [(17,11), (4,2), (2,1), (9,5), (18,12), (13,8), (19,13), (20,14), (7,4), (21,15), (10,6), (14,9), (5,3), (1,1), (3,2), (15,10), (11,7), (8,5), (16,11), (6,4), (12,8)]⟩,
  ⟨(325939/20800), [(2,1), (14,9), (10,6), (7,4), (15,10), (5,3), (11,7), (16,11), (3,2), (1,1), (8,5), (17,12), (12,8), (18,13), (19,14), (6,4), (20,15), (9,6), (21,16), (13,9), (4,3)]⟩,
  ⟨(342917/20800), [(7,4), (16,11), (11,7), (17,12), (18,13), (5,3), (19,14), (8,5), (20,15), (21,16), (12,8), (3,2), (1,1), (13,9), (9,6), (6,4), (14,10), (4,3), (10,7), (15,11), (2,2)]⟩,
  ⟨(71979/4160), [(12,8), (8,5), (5,3), (13,9), (3,2), (9,6), (14,10), (1,1), (6,4), (15,11), (10,7), (16,12), (17,13), (4,3), (18,14), (7,5), (21,17), (19,15), (20,16), (11,8), (2,2)]⟩,
  ⟨(487511/27200), [(13,9), (5,3), (14,10), (9,6), (15,11), (3,2), (16,12), (6,4), (21,17), (17,13), (20,16), (18,14), (1,1), (19,15), (10,7), (11,8), (4,3), (7,5), (12,9), (2,2), (8,6)]⟩,
  ⟨(29329/1600), [(15,11), (9,6), (21,17), (16,12), (20,16), (17,13), (19,15), (18,14), (3,2), (6,4), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (13,10), (2,2), (8,6), (5,4), (14,11)]⟩,
  ⟨(6127/320), [(10,7), (6,4), (3,2), (11,8), (12,9), (1,1), (7,5), (4,3), (13,10), (21,18), (14,11), (8,6), (20,17), (15,12), (19,16), (16,13), (18,15), (17,14), (2,2), (5,4), (9,7)]⟩,
  ⟨(31941/1600), [(6,4), (3,2), (21,18), (12,9), (20,17), (13,10), (7,5), (19,16), (14,11), (18,15), (15,12), (17,14), (16,13), (1,1), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9)]⟩,
  ⟨(265631/12800), [(3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (10,8), (21,19), (5,4), (2,2), (11,9), (20,18), (12,10), (19,17), (6,5), (13,11), (18,16), (14,12), (17,15), (15,13), (16,14)]⟩,
  ⟨(2737/128), [(3,2), (8,6), (4,3), (21,19), (9,7), (1,1), (20,18), (10,8), (5,4), (19,17), (11,9), (18,16), (12,10), (2,2), (17,15), (13,11), (16,14), (14,12), (15,13), (6,5), (7,6)]⟩,
  ⟨(5543/256), [(9,7), (19,17), (4,3), (10,8), (18,16), (11,9), (17,15), (1,1), (12,10), (16,14), (13,11), (15,13), (5,4), (14,12), (6,5), (2,2), (7,6), (21,20), (3,3), (8,7), (20,19)]⟩,
  ⟨(71037/3200), [(9,7), (18,16), (10,8), (17,15), (4,3), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (1,1), (5,4), (6,5), (21,20), (2,2), (7,6), (20,19), (8,7), (19,18), (3,3)]⟩
]
private theorem ramseyMidpoint10Paths2_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (71037/3200) (⟨0, by decide⟩ : Fin 22) (291983/20800)
      ramseyMidpoint10Paths2 = true := by decide +kernel

private def ramseyMidpoint10Paths3 : List (RamseyCell 22) := [
  ⟨(143799/6400), [(10,8), (16,14), (11,9), (15,13), (4,3), (12,10), (14,12), (13,11), (5,4), (1,1), (21,20), (6,5), (20,19), (2,2), (7,6), (19,18), (8,7), (18,17), (3,3), (9,8), (17,16)]⟩,
  ⟨(292591/12800), [(15,13), (11,9), (14,12), (12,10), (4,3), (13,11), (21,20), (5,4), (1,1), (20,19), (6,5), (2,2), (19,18), (7,6), (18,17), (8,7), (3,3), (17,16), (9,8), (16,15), (10,9)]⟩,
  ⟨(149023/6400), [(5,4), (19,18), (1,1), (6,5), (18,17), (7,6), (17,16), (2,2), (8,7), (16,15), (9,8), (15,14), (10,9), (14,13), (11,10), (13,12), (3,3), (21,21), (12,11), (4,4), (20,20)]⟩,
  ⟨(303039/12800), [(5,4), (18,17), (1,1), (6,5), (17,16), (7,6), (16,15), (8,7), (2,2), (15,14), (21,21), (9,8), (14,13), (10,9), (13,12), (11,10), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(154247/6400), [(5,4), (17,16), (6,5), (16,15), (1,1), (21,21), (7,6), (15,14), (8,7), (14,13), (9,8), (13,12), (10,9), (12,11), (2,2), (20,20), (11,10), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(313487/12800), [(5,4), (16,15), (6,5), (21,21), (15,14), (1,1), (7,6), (14,13), (8,7), (13,12), (9,8), (20,20), (12,11), (10,9), (11,10), (2,2), (19,19), (3,3), (18,18), (4,4), (17,17)]⟩,
  ⟨(159471/6400), [(20,20), (6,5), (14,13), (7,6), (13,12), (8,7), (12,11), (9,8), (11,10), (1,1), (19,19), (10,9), (2,2), (18,18), (3,3), (17,17), (21,22), (4,4), (16,16), (5,5), (15,15)]⟩,
  ⟨(64787/2560), [(6,5), (13,12), (7,6), (12,11), (8,7), (19,19), (11,10), (9,8), (10,9), (1,1), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (5,5), (20,21), (14,14)]⟩,
  ⟨(32939/1280), [(18,18), (9,8), (1,1), (17,17), (21,22), (2,2), (16,16), (20,21), (3,3), (15,15), (4,4), (14,14), (19,20), (5,5), (13,13), (6,6), (12,12), (7,7), (11,11), (8,8), (10,10)]⟩,
  ⟨(334383/12800), [(17,17), (1,1), (16,16), (20,21), (2,2), (15,15), (3,3), (14,14), (19,20), (4,4), (13,13), (5,5), (12,12), (18,19), (6,6), (11,11), (7,7), (10,10), (8,8), (9,9), (21,23)]⟩,
  ⟨(169919/6400), [(16,16), (20,21), (1,1), (15,15), (19,20), (2,2), (14,14), (3,3), (13,13), (18,19), (4,4), (12,12), (5,5), (11,11), (21,23), (6,6), (10,10), (7,7), (9,9), (17,18), (8,8)]⟩,
  ⟨(344831/12800), [(15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (18,19), (12,12), (4,4), (21,23), (11,11), (5,5), (10,10), (6,6), (17,18), (9,9), (7,7), (8,8), (20,22), (16,17)]⟩
]
private theorem ramseyMidpoint10Paths3_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (344831/12800) (⟨0, by decide⟩ : Fin 22) (71037/3200)
      ramseyMidpoint10Paths3 = true := by decide +kernel

private def ramseyMidpoint10Paths4 : List (RamseyCell 22) := [
  ⟨(43807/1600), [(19,20), (14,14), (1,1), (13,13), (2,2), (18,19), (21,23), (12,12), (3,3), (11,11), (4,4), (17,18), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (20,22), (16,17), (15,16)]⟩,
  ⟨(89321/3200), [(13,13), (1,1), (12,12), (17,18), (2,2), (11,11), (20,22), (3,3), (10,10), (4,4), (16,17), (9,9), (5,5), (8,8), (6,6), (7,7), (19,21), (15,16), (14,15), (18,20), (21,24)]⟩,
  ⟨(860283/30400), [(12,12), (20,22), (1,1), (11,11), (16,17), (2,2), (10,10), (3,3), (9,9), (19,21), (4,4), (8,8), (5,5), (7,7), (6,6), (15,16), (14,15), (18,20), (21,24), (13,14), (17,19)]⟩,
  ⟨(186431/6400), [(16,17), (19,21), (10,10), (1,1), (9,9), (2,2), (15,16), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (21,24), (18,20), (14,15), (13,14), (17,19), (20,23), (12,13), (11,12)]⟩,
  ⟨(38331/1280), [(8,8), (1,1), (14,15), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (20,23), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (10,11), (21,25), (15,17), (18,21), (9,10)]⟩,
  ⟨(48947/1600), [(7,7), (13,14), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (9,10), (20,24), (14,16), (17,20), (8,9)]⟩,
  ⟨(50051/1600), [(5,5), (1,1), (4,4), (2,2), (3,3), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (8,9), (19,23), (13,15), (7,8), (16,19), (21,26), (6,7), (12,14)]⟩,
  ⟨(50747/1600), [(4,4), (1,1), (3,3), (20,24), (2,2), (11,12), (10,11), (17,20), (14,16), (9,10), (19,23), (13,15), (21,26), (8,9), (16,19), (7,8), (12,14), (6,7), (18,22), (5,6), (15,18)]⟩,
  ⟨(4145/128), [(2,2), (1,1), (10,11), (19,23), (21,26), (9,10), (13,15), (16,19), (8,9), (18,22), (12,14), (7,8), (20,25), (15,18), (6,7), (11,13), (5,6), (4,5), (17,21), (3,4), (14,17)]⟩,
  ⟨33, [(13,15), (9,10), (18,22), (20,25), (8,9), (12,14), (15,18), (7,8), (17,21), (11,13), (6,7), (14,17), (19,24), (21,27), (5,6), (4,5), (10,12), (3,4), (2,3), (16,20), (1,2)]⟩
]
private theorem ramseyMidpoint10Paths4_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (344831/12800)
      ramseyMidpoint10Paths4 = true := by decide +kernel

private def ramseyMidpoint10Join0 := ramseyMidpoint10Paths0 ++ ramseyMidpoint10Paths1
private theorem ramseyMidpoint10Join0_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (291983/20800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Join0 = true := ramseyCellCheck_append ramseyMidpoint10Paths0_checked ramseyMidpoint10Paths1_checked

private def ramseyMidpoint10Join1 := ramseyMidpoint10Paths2 ++ ramseyMidpoint10Paths3
private theorem ramseyMidpoint10Join1_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (344831/12800) (⟨0, by decide⟩ : Fin 22) (291983/20800)
      ramseyMidpoint10Join1 = true := ramseyCellCheck_append ramseyMidpoint10Paths2_checked ramseyMidpoint10Paths3_checked

private def ramseyMidpoint10Join2 := ramseyMidpoint10Join0 ++ ramseyMidpoint10Join1
private theorem ramseyMidpoint10Join2_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (344831/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Join2 = true := ramseyCellCheck_append ramseyMidpoint10Join0_checked ramseyMidpoint10Join1_checked

private def ramseyMidpoint10Join3 := ramseyMidpoint10Join2 ++ ramseyMidpoint10Paths4
private theorem ramseyMidpoint10Join3_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Join3 = true := ramseyCellCheck_append ramseyMidpoint10Join2_checked ramseyMidpoint10Paths4_checked

private theorem ramseyMidpoint10 : ramseyMaxGap 33 22 (653/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint10Join3_checked
  have h := ramseyBound_of_numericCover 33 (653/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab10 :
    ∀ u ∈ Set.Icc ((323/800) : ℝ) (33/80), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (323/800) (33/80)
  convert ramseyMidpoint10 using 1 <;> norm_num

private def ramseyMidpoint11Paths0 : List (RamseyCell 22) := [
  ⟨(3043/4800), [(8,1), (17,4), (21,6), (19,5), (7,1), (11,2), (14,3), (6,1), (16,4), (10,2), (5,1), (18,5), (20,6), (13,3), (4,1), (9,2), (3,1), (2,1), (15,4), (1,1), (12,3)]⟩,
  ⟨(7087/6400), [(19,5), (8,1), (14,3), (11,2), (7,1), (16,4), (6,1), (20,6), (18,5), (10,2), (13,3), (5,1), (4,1), (9,2), (15,4), (3,1), (2,1), (12,3), (21,7), (17,5), (1,1)]⟩,
  ⟨(7087/4800), [(11,2), (7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (15,4), (21,7), (9,2), (4,1), (17,5), (19,6), (12,3), (3,1), (2,1), (8,2), (1,1), (14,4)]⟩,
  ⟨(28779/13600), [(7,1), (13,3), (10,2), (6,1), (21,7), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (3,1), (14,4), (8,2), (20,7), (2,1), (11,3), (16,5), (18,6), (1,1)]⟩,
  ⟨(11131/4800), [(13,3), (21,7), (10,2), (6,1), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (14,4), (3,1), (8,2), (20,7), (16,5), (18,6), (11,3), (2,1), (1,1), (7,2)]⟩,
  ⟨(15963/5600), [(10,2), (19,6), (15,4), (17,5), (6,1), (12,3), (9,2), (5,1), (20,7), (14,4), (4,1), (18,6), (16,5), (8,2), (11,3), (3,1), (2,1), (21,8), (7,2), (13,4), (1,1)]⟩,
  ⟨(2699/800), [(20,7), (12,3), (9,2), (18,6), (14,4), (5,1), (16,5), (21,8), (4,1), (11,3), (8,2), (3,1), (19,7), (13,4), (7,2), (17,6), (15,5), (2,1), (10,3), (1,1), (6,2)]⟩,
  ⟨(19219/4800), [(5,1), (11,3), (19,7), (8,2), (13,4), (17,6), (4,1), (15,5), (3,1), (10,3), (20,8), (7,2), (2,1), (12,4), (18,7), (6,2), (14,5), (16,6), (1,1), (9,3), (21,9)]⟩,
  ⟨(25399/5600), [(19,7), (5,1), (11,3), (8,2), (17,6), (13,4), (15,5), (4,1), (20,8), (10,3), (7,2), (3,1), (18,7), (12,4), (2,1), (16,6), (21,9), (14,5), (6,2), (9,3), (1,1)]⟩,
  ⟨(7927/1600), [(8,2), (4,1), (18,7), (10,3), (21,9), (7,2), (16,6), (12,4), (3,1), (14,5), (19,8), (2,1), (9,3), (6,2), (1,1), (17,7), (11,4), (15,6), (5,2), (13,5), (20,9)]⟩,
  ⟨(49113/8800), [(18,7), (21,9), (10,3), (4,1), (16,6), (7,2), (12,4), (14,5), (19,8), (3,1), (9,3), (6,2), (2,1), (17,7), (11,4), (20,9), (15,6), (13,5), (1,1), (5,2), (8,3)]⟩,
  ⟨(371/64), [(16,6), (10,3), (4,1), (14,5), (12,4), (19,8), (7,2), (3,1), (17,7), (9,3), (20,9), (6,2), (15,6), (11,4), (2,1), (13,5), (21,10), (1,1), (18,8), (8,3), (5,2)]⟩
]
private theorem ramseyMidpoint11Paths0_checked :
    ramseyCellCheck 33 (337/800) (563/80) (371/64) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Paths0 = true := by decide +kernel

private def ramseyMidpoint11Paths1 : List (RamseyCell 22) := [
  ⟨(56527/8800), [(4,1), (7,2), (17,7), (20,9), (9,3), (3,1), (15,6), (6,2), (11,4), (13,5), (21,10), (18,8), (2,1), (8,3), (5,2), (1,1), (16,7), (10,4), (19,9), (14,6), (12,5)]⟩,
  ⟨(10623/1600), [(4,1), (15,6), (9,3), (21,10), (13,5), (11,4), (3,1), (18,8), (6,2), (2,1), (16,7), (8,3), (19,9), (5,2), (14,6), (10,4), (1,1), (12,5), (20,10), (17,8), (7,3)]⟩,
  ⟨(63941/8800), [(9,3), (18,8), (13,5), (11,4), (3,1), (6,2), (16,7), (19,9), (8,3), (2,1), (14,6), (10,4), (5,2), (12,5), (20,10), (17,8), (1,1), (7,3), (4,2), (21,11), (15,7)]⟩,
  ⟨(6349/800), [(19,9), (16,7), (6,2), (3,1), (14,6), (20,10), (8,3), (12,5), (17,8), (10,4), (2,1), (5,2), (21,11), (15,7), (18,9), (1,1), (7,3), (13,6), (4,2), (9,4), (11,5)]⟩,
  ⟨(14271/1760), [(20,10), (6,2), (14,6), (3,1), (17,8), (8,3), (12,5), (21,11), (10,4), (2,1), (5,2), (15,7), (18,9), (7,3), (13,6), (1,1), (9,4), (11,5), (19,10), (4,2), (16,8)]⟩,
  ⟨(7023/800), [(6,2), (21,11), (12,5), (3,1), (8,3), (10,4), (18,9), (15,7), (5,2), (2,1), (13,6), (19,10), (7,3), (11,5), (16,8), (9,4), (1,1), (4,2), (20,11), (14,7), (17,9)]⟩,
  ⟨(78769/8800), [(8,3), (10,4), (18,9), (3,1), (15,7), (19,10), (5,2), (13,6), (2,1), (16,8), (7,3), (11,5), (20,11), (9,4), (1,1), (4,2), (14,7), (21,12), (17,9), (6,3), (12,6)]⟩,
  ⟨(7697/800), [(3,1), (19,10), (13,6), (16,8), (5,2), (20,11), (11,5), (2,1), (7,3), (9,4), (21,12), (17,9), (14,7), (4,2), (1,1), (12,6), (18,10), (6,3), (10,5), (15,8), (8,4)]⟩,
  ⟨(56517/5600), [(13,6), (16,8), (21,12), (5,2), (11,5), (17,9), (7,3), (9,4), (2,1), (14,7), (18,10), (4,2), (12,6), (1,1), (15,8), (6,3), (10,5), (19,11), (8,4), (20,12), (3,2)]⟩,
  ⟨(75223/7200), [(11,5), (17,9), (5,2), (9,4), (14,7), (7,3), (2,1), (18,10), (12,6), (15,8), (4,2), (19,11), (10,5), (1,1), (6,3), (8,4), (20,12), (16,9), (13,7), (21,13), (3,2)]⟩,
  ⟨(8653/800), [(14,7), (5,2), (9,4), (18,10), (7,3), (2,1), (19,11), (12,6), (15,8), (20,12), (4,2), (10,5), (6,3), (16,9), (8,4), (1,1), (21,13), (13,7), (17,10), (3,2), (11,6)]⟩,
  ⟨(73087/6400), [(7,3), (15,8), (12,6), (20,12), (21,13), (2,1), (16,9), (10,5), (4,2), (13,7), (8,4), (6,3), (17,10), (1,1), (11,6), (14,8), (18,11), (3,2), (9,5), (19,12), (5,3)]⟩
]
private theorem ramseyMidpoint11Paths1_checked :
    ramseyCellCheck 33 (337/800) (563/80) (73087/6400) (⟨0, by decide⟩ : Fin 22) (371/64)
      ramseyMidpoint11Paths1 = true := by decide +kernel

private def ramseyMidpoint11Paths2 : List (RamseyCell 22) := [
  ⟨(17471/1440), [(16,9), (10,5), (13,7), (2,1), (17,10), (8,4), (4,2), (6,3), (18,11), (14,8), (11,6), (19,12), (1,1), (9,5), (20,13), (15,9), (3,2), (7,4), (12,7), (21,14), (5,3)]⟩,
  ⟨(10001/800), [(17,10), (10,5), (13,7), (18,11), (2,1), (8,4), (4,2), (14,8), (6,3), (19,12), (11,6), (20,13), (15,9), (21,14), (1,1), (9,5), (12,7), (3,2), (7,4), (16,10), (5,3)]⟩,
  ⟨(31351/2400), [(14,8), (8,4), (20,13), (2,1), (11,6), (21,14), (6,3), (4,2), (15,9), (9,5), (12,7), (16,10), (1,1), (7,4), (17,11), (3,2), (5,3), (13,8), (10,6), (18,12), (19,13)]⟩,
  ⟨(2191/160), [(11,6), (15,9), (6,3), (2,1), (4,2), (16,10), (12,7), (9,5), (17,11), (7,4), (1,1), (13,8), (18,12), (5,3), (3,2), (10,6), (19,13), (14,9), (20,14), (21,15), (8,5)]⟩,
  ⟨(33373/2400), [(6,3), (2,1), (4,2), (16,10), (12,7), (9,5), (17,11), (18,12), (7,4), (13,8), (1,1), (19,13), (10,6), (5,3), (3,2), (20,14), (21,15), (14,9), (8,5), (11,7), (15,10)]⟩,
  ⟨(11629/800), [(4,2), (2,1), (9,5), (18,12), (19,13), (13,8), (20,14), (21,15), (7,4), (10,6), (14,9), (5,3), (1,1), (3,2), (15,10), (11,7), (8,5), (16,11), (6,4), (17,12), (12,8)]⟩,
  ⟨(7079/480), [(4,2), (20,14), (21,15), (2,1), (13,8), (7,4), (10,6), (14,9), (5,3), (15,10), (1,1), (3,2), (11,7), (8,5), (16,11), (17,12), (12,8), (6,4), (18,13), (19,14), (9,6)]⟩,
  ⟨(12303/800), [(2,1), (14,9), (10,6), (7,4), (15,10), (5,3), (11,7), (16,11), (3,2), (1,1), (8,5), (17,12), (12,8), (18,13), (19,14), (6,4), (20,15), (9,6), (21,16), (13,9), (4,3)]⟩,
  ⟨(37417/2400), [(2,1), (10,6), (7,4), (15,10), (16,11), (11,7), (5,3), (17,12), (8,5), (18,13), (3,2), (19,14), (1,1), (20,15), (21,16), (12,8), (6,4), (9,6), (13,9), (4,3), (14,10)]⟩,
  ⟨(12977/800), [(7,4), (16,11), (17,12), (11,7), (18,13), (5,3), (19,14), (20,15), (21,16), (8,5), (12,8), (3,2), (1,1), (13,9), (9,6), (6,4), (14,10), (4,3), (10,7), (15,11), (2,2)]⟩,
  ⟨(39439/2400), [(19,14), (20,15), (11,7), (5,3), (8,5), (12,8), (3,2), (13,9), (1,1), (9,6), (6,4), (14,10), (15,11), (10,7), (4,3), (16,12), (17,13), (7,5), (2,2), (18,14), (21,17)]⟩,
  ⟨(41233/2400), [(12,8), (8,5), (5,3), (13,9), (14,10), (3,2), (9,6), (15,11), (1,1), (6,4), (16,12), (10,7), (17,13), (21,17), (18,14), (20,16), (19,15), (4,3), (7,5), (11,8), (2,2)]⟩
]
private theorem ramseyMidpoint11Paths2_checked :
    ramseyCellCheck 33 (337/800) (563/80) (41233/2400) (⟨0, by decide⟩ : Fin 22) (73087/6400)
      ramseyMidpoint11Paths2 = true := by decide +kernel

private def ramseyMidpoint11Paths3 : List (RamseyCell 22) := [
  ⟨(25391/1440), [(8,5), (13,9), (5,3), (14,10), (9,6), (15,11), (3,2), (16,12), (21,17), (6,4), (17,13), (20,16), (18,14), (19,15), (1,1), (10,7), (11,8), (4,3), (7,5), (12,9), (2,2)]⟩,
  ⟨(43483/2400), [(16,12), (19,15), (17,13), (18,14), (9,6), (3,2), (6,4), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (13,10), (8,6), (2,2), (14,11), (21,18), (15,12), (5,4), (20,17)]⟩,
  ⟨(133021/7200), [(9,6), (10,7), (3,2), (6,4), (11,8), (1,1), (7,5), (12,9), (4,3), (13,10), (8,6), (14,11), (2,2), (21,18), (15,12), (20,17), (5,4), (16,13), (19,16), (17,14), (18,15)]⟩,
  ⟨(9101/480), [(10,7), (6,4), (3,2), (11,8), (12,9), (7,5), (21,18), (1,1), (13,10), (20,17), (4,3), (14,11), (19,16), (15,12), (18,15), (16,13), (17,14), (8,6), (2,2), (5,4), (9,7)]⟩,
  ⟨(47299/2400), [(6,4), (12,9), (20,17), (3,2), (13,10), (19,16), (14,11), (7,5), (18,15), (15,12), (17,14), (16,13), (1,1), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (11,9), (21,19)]⟩,
  ⟨(212677/10400), [(17,14), (14,11), (16,13), (15,12), (3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (5,4), (21,19), (10,8), (2,2), (20,18), (11,9), (19,17), (12,10), (6,5), (18,16), (13,11)]⟩,
  ⟨(49549/2400), [(3,2), (7,5), (8,6), (4,3), (21,19), (1,1), (9,7), (20,18), (10,8), (5,4), (19,17), (11,9), (18,16), (2,2), (12,10), (17,15), (13,11), (16,14), (14,12), (15,13), (6,5)]⟩,
  ⟨(56961/2720), [(3,2), (8,6), (21,19), (4,3), (9,7), (1,1), (20,18), (10,8), (19,17), (5,4), (11,9), (18,16), (12,10), (17,15), (2,2), (13,11), (16,14), (14,12), (15,13), (6,5), (7,6)]⟩,
  ⟨(102463/4800), [(8,6), (20,18), (9,7), (4,3), (19,17), (10,8), (1,1), (18,16), (11,9), (17,15), (5,4), (12,10), (16,14), (13,11), (15,13), (14,12), (2,2), (6,5), (7,6), (21,20), (3,3)]⟩,
  ⟨(296263/13600), [(9,7), (18,16), (4,3), (10,8), (17,15), (11,9), (16,14), (12,10), (15,13), (1,1), (13,11), (14,12), (5,4), (6,5), (21,20), (2,2), (7,6), (20,19), (3,3), (8,7), (19,18)]⟩,
  ⟨(53029/2400), [(9,7), (17,15), (10,8), (4,3), (16,14), (11,9), (15,13), (12,10), (14,12), (13,11), (1,1), (5,4), (21,20), (6,5), (2,2), (20,19), (7,6), (19,18), (3,3), (8,7), (18,17)]⟩,
  ⟨(143919/6400), [(4,3), (21,20), (5,4), (20,19), (1,1), (6,5), (19,18), (2,2), (7,6), (18,17), (8,7), (17,16), (9,8), (3,3), (16,15), (10,9), (15,14), (11,10), (14,13), (12,11), (13,12)]⟩
]
private theorem ramseyMidpoint11Paths3_checked :
    ramseyCellCheck 33 (337/800) (563/80) (143919/6400) (⟨0, by decide⟩ : Fin 22) (41233/2400)
      ramseyMidpoint11Paths3 = true := by decide +kernel

private def ramseyMidpoint11Paths4 : List (RamseyCell 22) := [
  ⟨(55051/2400), [(4,3), (20,19), (5,4), (19,18), (1,1), (6,5), (18,17), (7,6), (2,2), (17,16), (8,7), (16,15), (9,8), (15,14), (3,3), (10,9), (14,13), (11,10), (13,12), (21,21), (12,11)]⟩,
  ⟨(149311/6400), [(5,4), (18,17), (1,1), (6,5), (17,16), (7,6), (16,15), (2,2), (8,7), (15,14), (21,21), (9,8), (14,13), (10,9), (13,12), (11,10), (12,11), (3,3), (20,20), (4,4), (19,19)]⟩,
  ⟨(57073/2400), [(5,4), (17,16), (6,5), (1,1), (16,15), (21,21), (7,6), (15,14), (8,7), (14,13), (2,2), (9,8), (13,12), (10,9), (12,11), (20,20), (11,10), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(154703/6400), [(17,16), (5,4), (16,15), (21,21), (6,5), (1,1), (15,14), (7,6), (14,13), (8,7), (20,20), (13,12), (9,8), (12,11), (10,9), (2,2), (11,10), (19,19), (3,3), (18,18), (4,4)]⟩,
  ⟨(11819/480), [(15,14), (20,20), (6,5), (14,13), (7,6), (13,12), (1,1), (8,7), (12,11), (9,8), (11,10), (19,19), (10,9), (2,2), (18,18), (3,3), (17,17), (21,22), (4,4), (16,16), (5,5)]⟩,
  ⟨(32019/1280), [(14,13), (6,5), (13,12), (7,6), (19,19), (12,11), (8,7), (11,10), (9,8), (1,1), (10,9), (18,18), (2,2), (17,17), (3,3), (21,22), (16,16), (4,4), (15,15), (20,21), (5,5)]⟩,
  ⟨(345579/13600), [(7,6), (11,10), (8,7), (10,9), (9,8), (18,18), (1,1), (17,17), (21,22), (2,2), (16,16), (3,3), (20,21), (15,15), (4,4), (14,14), (5,5), (19,20), (13,13), (6,6), (12,12)]⟩,
  ⟨(165487/6400), [(8,7), (9,8), (21,22), (17,17), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (14,14), (4,4), (19,20), (13,13), (5,5), (12,12), (6,6), (11,11), (18,19), (7,7), (10,10)]⟩,
  ⟨(357037/13600), [(16,16), (1,1), (20,21), (15,15), (2,2), (19,20), (14,14), (3,3), (13,13), (4,4), (12,12), (5,5), (18,19), (11,11), (6,6), (10,10), (7,7), (9,9), (8,8), (21,23), (17,18)]⟩,
  ⟨(170879/6400), [(15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (18,19), (12,12), (4,4), (21,23), (11,11), (5,5), (10,10), (6,6), (17,18), (9,9), (7,7), (8,8), (20,22), (16,17)]⟩,
  ⟨(21583/800), [(19,20), (14,14), (1,1), (18,19), (13,13), (2,2), (21,23), (12,12), (3,3), (11,11), (4,4), (17,18), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (20,22), (16,17), (15,16)]⟩,
  ⟨(375463/13600), [(21,23), (13,13), (1,1), (12,12), (17,18), (2,2), (11,11), (20,22), (3,3), (10,10), (4,4), (16,17), (9,9), (5,5), (8,8), (6,6), (7,7), (19,21), (15,16), (14,15), (18,20)]⟩
]
private theorem ramseyMidpoint11Paths4_checked :
    ramseyCellCheck 33 (337/800) (563/80) (375463/13600) (⟨0, by decide⟩ : Fin 22) (143919/6400)
      ramseyMidpoint11Paths4 = true := by decide +kernel

private def ramseyMidpoint11Paths5 : List (RamseyCell 22) := [
  ⟨(22257/800), [(17,18), (12,12), (1,1), (20,22), (11,11), (2,2), (16,17), (10,10), (3,3), (9,9), (4,4), (8,8), (5,5), (19,21), (7,7), (6,6), (15,16), (14,15), (21,24), (18,20), (13,14)]⟩,
  ⟨(22807/800), [(11,11), (1,1), (16,17), (10,10), (2,2), (19,21), (9,9), (3,3), (8,8), (4,4), (15,16), (7,7), (5,5), (6,6), (21,24), (18,20), (14,15), (13,14), (17,19), (20,23), (12,13)]⟩,
  ⟨(255253/8800), [(10,10), (1,1), (15,16), (21,24), (9,9), (2,2), (8,8), (18,20), (3,3), (7,7), (4,4), (6,6), (5,5), (14,15), (20,23), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12)]⟩,
  ⟨(4721/160), [(14,15), (8,8), (20,23), (1,1), (7,7), (2,2), (17,19), (6,6), (3,3), (5,5), (4,4), (13,14), (12,13), (19,22), (16,18), (11,12), (21,25), (15,17), (10,11), (18,21), (9,10)]⟩,
  ⟨(24099/800), [(7,7), (1,1), (13,14), (6,6), (2,2), (5,5), (3,3), (4,4), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (9,10), (20,24), (14,16), (8,9), (17,20)]⟩,
  ⟨(24279/800), [(6,6), (1,1), (16,18), (5,5), (2,2), (4,4), (3,3), (21,25), (12,13), (11,12), (18,21), (15,17), (10,11), (20,24), (14,16), (9,10), (17,20), (8,9), (13,15), (7,8), (19,23)]⟩,
  ⟨(24773/800), [(12,13), (5,5), (1,1), (4,4), (2,2), (3,3), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (8,9), (19,23), (13,15), (7,8), (21,26), (16,19), (6,7)]⟩,
  ⟨(24953/800), [(4,4), (1,1), (15,17), (3,3), (2,2), (20,24), (11,12), (10,11), (17,20), (14,16), (9,10), (19,23), (13,15), (21,26), (8,9), (16,19), (7,8), (12,14), (6,7), (18,22), (5,6)]⟩,
  ⟨(25503/800), [(3,3), (1,1), (2,2), (17,20), (14,16), (10,11), (19,23), (21,26), (9,10), (13,15), (16,19), (8,9), (7,8), (18,22), (12,14), (6,7), (20,25), (15,18), (5,6), (11,13), (4,5)]⟩,
  ⟨(491961/15200), [(21,26), (2,2), (1,1), (10,11), (16,19), (13,15), (9,10), (18,22), (8,9), (20,25), (12,14), (15,18), (7,8), (6,7), (11,13), (17,21), (5,6), (4,5), (14,17), (19,24), (3,4)]⟩,
  ⟨(26291/800), [(9,10), (20,25), (15,18), (8,9), (12,14), (7,8), (17,21), (21,27), (19,24), (11,13), (6,7), (14,17), (5,6), (10,12), (4,5), (16,20), (3,4), (13,16), (2,3), (1,2), (18,23)]⟩,
  ⟨33, [(9,10), (15,18), (12,14), (8,9), (17,21), (7,8), (21,27), (19,24), (11,13), (14,17), (6,7), (5,6), (10,12), (16,20), (4,5), (3,4), (13,16), (18,23), (2,3), (1,2), (20,26)]⟩
]
private theorem ramseyMidpoint11Paths5_checked :
    ramseyCellCheck 33 (337/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (375463/13600)
      ramseyMidpoint11Paths5 = true := by decide +kernel

private def ramseyMidpoint11Join0 := ramseyMidpoint11Paths0 ++ ramseyMidpoint11Paths1
private theorem ramseyMidpoint11Join0_checked :
    ramseyCellCheck 33 (337/800) (563/80) (73087/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Join0 = true := ramseyCellCheck_append ramseyMidpoint11Paths0_checked ramseyMidpoint11Paths1_checked

private def ramseyMidpoint11Join1 := ramseyMidpoint11Paths2 ++ ramseyMidpoint11Paths3
private theorem ramseyMidpoint11Join1_checked :
    ramseyCellCheck 33 (337/800) (563/80) (143919/6400) (⟨0, by decide⟩ : Fin 22) (73087/6400)
      ramseyMidpoint11Join1 = true := ramseyCellCheck_append ramseyMidpoint11Paths2_checked ramseyMidpoint11Paths3_checked

private def ramseyMidpoint11Join2 := ramseyMidpoint11Paths4 ++ ramseyMidpoint11Paths5
private theorem ramseyMidpoint11Join2_checked :
    ramseyCellCheck 33 (337/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (143919/6400)
      ramseyMidpoint11Join2 = true := ramseyCellCheck_append ramseyMidpoint11Paths4_checked ramseyMidpoint11Paths5_checked

private def ramseyMidpoint11Join3 := ramseyMidpoint11Join0 ++ ramseyMidpoint11Join1
private theorem ramseyMidpoint11Join3_checked :
    ramseyCellCheck 33 (337/800) (563/80) (143919/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Join3 = true := ramseyCellCheck_append ramseyMidpoint11Join0_checked ramseyMidpoint11Join1_checked

private def ramseyMidpoint11Join4 := ramseyMidpoint11Join3 ++ ramseyMidpoint11Join2
private theorem ramseyMidpoint11Join4_checked :
    ramseyCellCheck 33 (337/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Join4 = true := ramseyCellCheck_append ramseyMidpoint11Join3_checked ramseyMidpoint11Join2_checked

private theorem ramseyMidpoint11 : ramseyMaxGap 33 22 (337/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint11Join4_checked
  have h := ramseyBound_of_numericCover 33 (337/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab11 :
    ∀ u ∈ Set.Icc ((33/80) : ℝ) (43/100), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (33/80) (43/100)
  convert ramseyMidpoint11 using 1 <;> norm_num

private def ramseyMidpoint12Paths0 : List (RamseyCell 22) := [
  ⟨(73/160), [(12,2), (21,6), (17,4), (19,5), (8,1), (7,1), (14,3), (11,2), (6,1), (16,4), (20,6), (18,5), (10,2), (5,1), (13,3), (4,1), (3,1), (9,2), (2,1), (15,4), (1,1)]⟩,
  ⟨(5071/4800), [(8,1), (14,3), (11,2), (7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (4,1), (15,4), (21,7), (9,2), (3,1), (17,5), (19,6), (12,3), (2,1), (1,1)]⟩,
  ⟨(9283/4800), [(7,1), (13,3), (21,7), (10,2), (6,1), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (3,1), (14,4), (20,7), (8,2), (2,1), (16,5), (18,6), (11,3), (1,1)]⟩,
  ⟨(19399/7200), [(6,1), (12,3), (20,7), (9,2), (5,1), (14,4), (18,6), (16,5), (4,1), (8,2), (11,3), (21,8), (3,1), (2,1), (13,4), (19,7), (7,2), (1,1), (15,5), (17,6), (10,3)]⟩,
  ⟨(2531/800), [(12,3), (18,6), (9,2), (14,4), (16,5), (5,1), (21,8), (11,3), (4,1), (8,2), (19,7), (13,4), (3,1), (17,6), (15,5), (7,2), (2,1), (10,3), (1,1), (20,8), (6,2)]⟩,
  ⟨(53189/13600), [(5,1), (19,7), (11,3), (8,2), (17,6), (13,4), (4,1), (15,5), (20,8), (3,1), (10,3), (7,2), (2,1), (18,7), (12,4), (16,6), (21,9), (6,2), (1,1), (14,5), (9,3)]⟩,
  ⟨(27823/6400), [(11,3), (17,6), (5,1), (13,4), (15,5), (8,2), (20,8), (4,1), (10,3), (18,7), (7,2), (21,9), (3,1), (12,4), (16,6), (14,5), (2,1), (6,2), (9,3), (19,8), (1,1)]⟩,
  ⟨(7591/1600), [(8,2), (4,1), (18,7), (21,9), (10,3), (7,2), (16,6), (12,4), (3,1), (14,5), (19,8), (2,1), (9,3), (6,2), (1,1), (17,7), (11,4), (20,9), (15,6), (5,2), (13,5)]⟩,
  ⟨(16303/3200), [(18,7), (10,3), (4,1), (16,6), (12,4), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (2,1), (20,9), (11,4), (15,6), (13,5), (1,1), (5,2), (8,3), (21,10)]⟩,
  ⟨(1799/320), [(16,6), (10,3), (4,1), (14,5), (19,8), (12,4), (7,2), (3,1), (17,7), (20,9), (9,3), (6,2), (15,6), (11,4), (2,1), (13,5), (21,10), (18,8), (1,1), (8,3), (5,2)]⟩,
  ⟨(19111/3200), [(4,1), (7,2), (20,9), (17,7), (9,3), (3,1), (15,6), (21,10), (11,4), (6,2), (13,5), (18,8), (2,1), (8,3), (5,2), (16,7), (1,1), (19,9), (10,4), (14,6), (12,5)]⟩,
  ⟨(10399/1600), [(4,1), (7,2), (15,6), (21,10), (9,3), (3,1), (13,5), (18,8), (11,4), (6,2), (2,1), (16,7), (19,9), (8,3), (5,2), (14,6), (1,1), (10,4), (12,5), (20,10), (17,8)]⟩
]
private theorem ramseyMidpoint12Paths0_checked :
    ramseyCellCheck 33 (351/800) (563/80) (10399/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Paths0 = true := by decide +kernel

private def ramseyMidpoint12Paths1 : List (RamseyCell 22) := [
  ⟨(21919/3200), [(9,3), (13,5), (11,4), (3,1), (6,2), (19,9), (16,7), (8,3), (14,6), (2,1), (20,10), (10,4), (12,5), (5,2), (17,8), (1,1), (21,11), (7,3), (15,7), (4,2), (18,9)]⟩,
  ⟨(11519/1600), [(9,3), (11,4), (19,9), (16,7), (3,1), (6,2), (14,6), (20,10), (8,3), (2,1), (12,5), (10,4), (17,8), (5,2), (21,11), (1,1), (15,7), (7,3), (18,9), (4,2), (13,6)]⟩,
  ⟨(103457/13600), [(6,2), (20,10), (3,1), (14,6), (17,8), (8,3), (12,5), (21,11), (10,4), (2,1), (5,2), (15,7), (18,9), (1,1), (7,3), (13,6), (4,2), (9,4), (11,5), (19,10), (16,8)]⟩,
  ⟨(24727/3200), [(20,10), (6,2), (3,1), (14,6), (17,8), (8,3), (21,11), (12,5), (10,4), (2,1), (5,2), (18,9), (15,7), (7,3), (1,1), (13,6), (19,10), (9,4), (4,2), (11,5), (16,8)]⟩,
  ⟨(12923/1600), [(14,6), (6,2), (17,8), (3,1), (21,11), (12,5), (8,3), (10,4), (18,9), (2,1), (15,7), (5,2), (13,6), (7,3), (19,10), (1,1), (11,5), (9,4), (16,8), (4,2), (20,11)]⟩,
  ⟨(5507/640), [(12,5), (18,9), (8,3), (3,1), (10,4), (15,7), (19,10), (5,2), (2,1), (13,6), (16,8), (7,3), (20,11), (11,5), (9,4), (1,1), (4,2), (21,12), (17,9), (14,7), (6,3)]⟩,
  ⟨(65317/7200), [(10,4), (8,3), (15,7), (3,1), (19,10), (13,6), (5,2), (16,8), (20,11), (2,1), (11,5), (7,3), (9,4), (21,12), (17,9), (14,7), (1,1), (4,2), (12,6), (18,10), (6,3)]⟩,
  ⟨(61807/6400), [(3,1), (20,11), (13,6), (16,8), (21,12), (5,2), (11,5), (2,1), (7,3), (17,9), (9,4), (14,7), (18,10), (4,2), (1,1), (12,6), (15,8), (6,3), (10,5), (19,11), (8,4)]⟩,
  ⟨(8147/800), [(17,9), (11,5), (5,2), (14,7), (9,4), (7,3), (18,10), (2,1), (12,6), (19,11), (15,8), (4,2), (1,1), (10,5), (20,12), (6,3), (8,4), (16,9), (21,13), (13,7), (3,2)]⟩,
  ⟨(67423/6400), [(11,5), (14,7), (5,2), (9,4), (18,10), (7,3), (2,1), (19,11), (12,6), (15,8), (20,12), (4,2), (10,5), (1,1), (6,3), (16,9), (8,4), (21,13), (13,7), (17,10), (3,2)]⟩,
  ⟨(71071/6400), [(5,2), (7,3), (15,8), (20,12), (12,6), (21,13), (2,1), (16,9), (10,5), (4,2), (13,7), (8,4), (6,3), (17,10), (1,1), (11,6), (18,11), (14,8), (3,2), (9,5), (19,12)]⟩,
  ⟨(28237/2400), [(16,9), (10,5), (2,1), (13,7), (17,10), (8,4), (4,2), (6,3), (18,11), (14,8), (11,6), (1,1), (19,12), (20,13), (9,5), (3,2), (15,9), (7,4), (5,3), (21,14), (12,7)]⟩
]
private theorem ramseyMidpoint12Paths1_checked :
    ramseyCellCheck 33 (351/800) (563/80) (28237/2400) (⟨0, by decide⟩ : Fin 22) (10399/1600)
      ramseyMidpoint12Paths1 = true := by decide +kernel

private def ramseyMidpoint12Paths2 : List (RamseyCell 22) := [
  ⟨(15731/1280), [(17,10), (10,5), (13,7), (18,11), (2,1), (8,4), (4,2), (14,8), (6,3), (19,12), (11,6), (20,13), (21,14), (15,9), (1,1), (9,5), (12,7), (3,2), (7,4), (16,10), (5,3)]⟩,
  ⟨(30343/2400), [(18,11), (19,12), (8,4), (2,1), (14,8), (6,3), (4,2), (20,13), (11,6), (21,14), (15,9), (9,5), (1,1), (12,7), (16,10), (7,4), (3,2), (5,3), (17,11), (13,8), (10,6)]⟩,
  ⟨(32449/2400), [(11,6), (15,9), (6,3), (2,1), (4,2), (16,10), (12,7), (9,5), (17,11), (18,12), (7,4), (1,1), (13,8), (5,3), (3,2), (19,13), (10,6), (20,14), (21,15), (14,9), (8,5)]⟩,
  ⟨(6911/480), [(12,7), (18,12), (4,2), (2,1), (9,5), (19,13), (20,14), (21,15), (13,8), (7,4), (10,6), (14,9), (5,3), (1,1), (3,2), (15,10), (11,7), (8,5), (16,11), (17,12), (6,4)]⟩,
  ⟨(36661/2400), [(2,1), (14,9), (10,6), (7,4), (15,10), (16,11), (5,3), (11,7), (17,12), (3,2), (1,1), (8,5), (18,13), (19,14), (20,15), (21,16), (12,8), (6,4), (9,6), (13,9), (4,3)]⟩,
  ⟨(38767/2400), [(7,4), (17,12), (18,13), (21,16), (19,14), (20,15), (11,7), (5,3), (8,5), (12,8), (3,2), (1,1), (13,9), (9,6), (6,4), (14,10), (15,11), (4,3), (10,7), (16,12), (2,2)]⟩,
  ⟨(40873/2400), [(12,8), (8,5), (5,3), (13,9), (14,10), (3,2), (9,6), (15,11), (1,1), (6,4), (16,12), (21,17), (17,13), (20,16), (18,14), (19,15), (10,7), (4,3), (7,5), (11,8), (2,2)]⟩,
  ⟨(84271/4800), [(5,3), (14,10), (15,11), (21,17), (9,6), (16,12), (20,16), (17,13), (3,2), (19,15), (18,14), (6,4), (1,1), (10,7), (11,8), (4,3), (7,5), (12,9), (2,2), (8,6), (13,10)]⟩,
  ⟨(42979/2400), [(16,12), (18,14), (17,13), (9,6), (3,2), (6,4), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (13,10), (8,6), (21,18), (2,2), (14,11), (20,17), (15,12), (5,4), (19,16)]⟩,
  ⟨(88483/4800), [(9,6), (10,7), (3,2), (6,4), (11,8), (1,1), (7,5), (12,9), (4,3), (13,10), (21,18), (14,11), (8,6), (20,17), (15,12), (2,2), (19,16), (16,13), (18,15), (17,14), (5,4)]⟩,
  ⟨(9017/480), [(10,7), (6,4), (3,2), (11,8), (12,9), (21,18), (7,5), (1,1), (13,10), (20,17), (14,11), (19,16), (4,3), (15,12), (18,15), (16,13), (17,14), (8,6), (2,2), (5,4), (9,7)]⟩,
  ⟨(31403/1600), [(6,4), (12,9), (19,16), (3,2), (13,10), (18,15), (14,11), (17,14), (15,12), (16,13), (7,5), (1,1), (4,3), (8,6), (9,7), (5,4), (2,2), (10,8), (21,19), (11,9), (20,18)]⟩
]
private theorem ramseyMidpoint12Paths2_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31403/1600) (⟨0, by decide⟩ : Fin 22) (28237/2400)
      ramseyMidpoint12Paths2 = true := by decide +kernel

private def ramseyMidpoint12Paths3 : List (RamseyCell 22) := [
  ⟨(176339/8800), [(3,2), (7,5), (8,6), (4,3), (1,1), (9,7), (21,19), (10,8), (5,4), (20,18), (2,2), (11,9), (19,17), (12,10), (18,16), (6,5), (13,11), (17,15), (14,12), (16,14), (15,13)]⟩,
  ⟨(55771/2720), [(3,2), (7,5), (8,6), (21,19), (4,3), (1,1), (9,7), (20,18), (10,8), (19,17), (5,4), (11,9), (18,16), (2,2), (12,10), (17,15), (13,11), (16,14), (14,12), (15,13), (6,5)]⟩,
  ⟨(184061/8800), [(8,6), (20,18), (9,7), (4,3), (19,17), (1,1), (10,8), (18,16), (11,9), (17,15), (5,4), (12,10), (16,14), (13,11), (15,13), (14,12), (2,2), (6,5), (7,6), (21,20), (3,3)]⟩,
  ⟨(118819/5600), [(8,6), (19,17), (9,7), (18,16), (4,3), (10,8), (17,15), (1,1), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12), (5,4), (2,2), (6,5), (21,20), (7,6), (20,19), (3,3)]⟩,
  ⟨(10379/480), [(9,7), (17,15), (10,8), (4,3), (16,14), (11,9), (15,13), (12,10), (14,12), (13,11), (1,1), (5,4), (21,20), (6,5), (2,2), (20,19), (7,6), (19,18), (3,3), (8,7), (18,17)]⟩,
  ⟨(35279/1600), [(9,7), (16,14), (10,8), (15,13), (4,3), (11,9), (14,12), (12,10), (13,11), (21,20), (1,1), (5,4), (20,19), (6,5), (2,2), (19,18), (7,6), (18,17), (8,7), (3,3), (17,16)]⟩,
  ⟨(54001/2400), [(4,3), (20,19), (5,4), (1,1), (19,18), (6,5), (18,17), (2,2), (7,6), (17,16), (8,7), (16,15), (9,8), (3,3), (15,14), (10,9), (14,13), (11,10), (21,21), (13,12), (12,11)]⟩,
  ⟨(36683/1600), [(4,3), (19,18), (5,4), (1,1), (18,17), (6,5), (17,16), (7,6), (2,2), (16,15), (8,7), (15,14), (9,8), (21,21), (14,13), (3,3), (10,9), (13,12), (11,10), (12,11), (20,20)]⟩,
  ⟨(56107/2400), [(5,4), (17,16), (1,1), (6,5), (16,15), (21,21), (7,6), (15,14), (8,7), (14,13), (2,2), (9,8), (20,20), (13,12), (10,9), (12,11), (11,10), (3,3), (19,19), (4,4), (18,18)]⟩,
  ⟨(152239/6400), [(5,4), (21,21), (16,15), (6,5), (1,1), (15,14), (7,6), (20,20), (14,13), (8,7), (13,12), (9,8), (12,11), (2,2), (10,9), (11,10), (19,19), (3,3), (18,18), (4,4), (17,17)]⟩,
  ⟨(58213/2400), [(5,4), (15,14), (6,5), (20,20), (14,13), (1,1), (7,6), (13,12), (8,7), (12,11), (9,8), (11,10), (19,19), (10,9), (2,2), (18,18), (3,3), (17,17), (4,4), (21,22), (16,16)]⟩,
  ⟨(31571/1280), [(6,5), (19,19), (13,12), (7,6), (12,11), (8,7), (11,10), (9,8), (1,1), (10,9), (18,18), (2,2), (17,17), (21,22), (3,3), (16,16), (4,4), (20,21), (15,15), (5,5), (14,14)]⟩
]
private theorem ramseyMidpoint12Paths3_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31571/1280) (⟨0, by decide⟩ : Fin 22) (31403/1600)
      ramseyMidpoint12Paths3 = true := by decide +kernel

private def ramseyMidpoint12Paths4 : List (RamseyCell 22) := [
  ⟨(60319/2400), [(6,5), (12,11), (7,6), (11,10), (8,7), (10,9), (18,18), (9,8), (1,1), (21,22), (17,17), (2,2), (16,16), (3,3), (20,21), (15,15), (4,4), (14,14), (5,5), (19,20), (13,13)]⟩,
  ⟨(163471/6400), [(7,6), (10,9), (8,7), (9,8), (21,22), (17,17), (1,1), (16,16), (2,2), (20,21), (15,15), (3,3), (19,20), (14,14), (4,4), (13,13), (5,5), (12,12), (6,6), (18,19), (11,11)]⟩,
  ⟨(2497/96), [(20,21), (16,16), (1,1), (15,15), (2,2), (19,20), (14,14), (3,3), (13,13), (4,4), (18,19), (12,12), (5,5), (21,23), (11,11), (6,6), (10,10), (7,7), (9,9), (17,18), (8,8)]⟩,
  ⟨(169087/6400), [(15,15), (1,1), (19,20), (14,14), (2,2), (13,13), (3,3), (18,19), (21,23), (12,12), (4,4), (11,11), (5,5), (17,18), (10,10), (6,6), (9,9), (7,7), (8,8), (20,22), (16,17)]⟩,
  ⟨(64531/2400), [(14,14), (1,1), (18,19), (21,23), (13,13), (2,2), (12,12), (3,3), (17,18), (11,11), (4,4), (10,10), (5,5), (20,22), (9,9), (6,6), (8,8), (7,7), (16,17), (19,21), (15,16)]⟩,
  ⟨(21851/800), [(21,23), (18,19), (13,13), (1,1), (17,18), (12,12), (2,2), (20,22), (11,11), (3,3), (10,10), (4,4), (16,17), (9,9), (5,5), (8,8), (6,6), (7,7), (19,21), (15,16), (14,15)]⟩,
  ⟨(379391/13600), [(20,22), (12,12), (1,1), (11,11), (16,17), (2,2), (10,10), (19,21), (3,3), (9,9), (4,4), (8,8), (5,5), (15,16), (7,7), (6,6), (21,24), (18,20), (14,15), (13,14), (17,19)]⟩,
  ⟨(22553/800), [(16,17), (11,11), (1,1), (19,21), (10,10), (2,2), (9,9), (3,3), (15,16), (8,8), (4,4), (7,7), (5,5), (21,24), (6,6), (18,20), (14,15), (13,14), (20,23), (17,19), (12,13)]⟩,
  ⟨(18539/640), [(15,16), (18,20), (9,9), (1,1), (8,8), (2,2), (14,15), (7,7), (3,3), (6,6), (4,4), (5,5), (20,23), (17,19), (13,14), (12,13), (16,18), (19,22), (11,12), (21,25), (10,11)]⟩,
  ⟨(23651/800), [(20,23), (14,15), (8,8), (1,1), (17,19), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (13,14), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11), (9,10)]⟩,
  ⟨(23957/800), [(7,7), (1,1), (13,14), (6,6), (2,2), (5,5), (3,3), (19,22), (4,4), (16,18), (21,25), (12,13), (11,12), (18,21), (15,17), (10,11), (20,24), (14,16), (9,10), (17,20), (8,9)]⟩,
  ⟨(24353/800), [(21,25), (16,18), (6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (12,13), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (8,9), (19,23), (13,15), (7,8)]⟩
]
private theorem ramseyMidpoint12Paths4_checked :
    ramseyCellCheck 33 (351/800) (563/80) (24353/800) (⟨0, by decide⟩ : Fin 22) (31571/1280)
      ramseyMidpoint12Paths4 = true := by decide +kernel

private def ramseyMidpoint12Paths5 : List (RamseyCell 22) := [
  ⟨(24659/800), [(5,5), (18,21), (1,1), (4,4), (2,2), (3,3), (15,17), (20,24), (11,12), (10,11), (17,20), (14,16), (9,10), (19,23), (21,26), (13,15), (8,9), (16,19), (7,8), (6,7), (12,14)]⟩,
  ⟨(30167/960), [(4,4), (1,1), (3,3), (2,2), (11,12), (17,20), (14,16), (10,11), (19,23), (21,26), (9,10), (13,15), (16,19), (8,9), (7,8), (18,22), (12,14), (6,7), (20,25), (15,18), (5,6)]⟩,
  ⟨(155047/4800), [(2,2), (1,1), (10,11), (16,19), (13,15), (9,10), (18,22), (20,25), (8,9), (12,14), (15,18), (7,8), (6,7), (17,21), (11,13), (5,6), (19,24), (21,27), (14,17), (4,5), (3,4)]⟩,
  ⟨33, [(9,10), (15,18), (12,14), (8,9), (17,21), (21,27), (19,24), (7,8), (11,13), (14,17), (6,7), (5,6), (16,20), (10,12), (4,5), (18,23), (13,16), (20,26), (3,4), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint12Paths5_checked :
    ramseyCellCheck 33 (351/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (24353/800)
      ramseyMidpoint12Paths5 = true := by decide +kernel

private def ramseyMidpoint12Join0 := ramseyMidpoint12Paths0 ++ ramseyMidpoint12Paths1
private theorem ramseyMidpoint12Join0_checked :
    ramseyCellCheck 33 (351/800) (563/80) (28237/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Join0 = true := ramseyCellCheck_append ramseyMidpoint12Paths0_checked ramseyMidpoint12Paths1_checked

private def ramseyMidpoint12Join1 := ramseyMidpoint12Paths2 ++ ramseyMidpoint12Paths3
private theorem ramseyMidpoint12Join1_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31571/1280) (⟨0, by decide⟩ : Fin 22) (28237/2400)
      ramseyMidpoint12Join1 = true := ramseyCellCheck_append ramseyMidpoint12Paths2_checked ramseyMidpoint12Paths3_checked

private def ramseyMidpoint12Join2 := ramseyMidpoint12Paths4 ++ ramseyMidpoint12Paths5
private theorem ramseyMidpoint12Join2_checked :
    ramseyCellCheck 33 (351/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (31571/1280)
      ramseyMidpoint12Join2 = true := ramseyCellCheck_append ramseyMidpoint12Paths4_checked ramseyMidpoint12Paths5_checked

private def ramseyMidpoint12Join3 := ramseyMidpoint12Join0 ++ ramseyMidpoint12Join1
private theorem ramseyMidpoint12Join3_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31571/1280) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Join3 = true := ramseyCellCheck_append ramseyMidpoint12Join0_checked ramseyMidpoint12Join1_checked

private def ramseyMidpoint12Join4 := ramseyMidpoint12Join3 ++ ramseyMidpoint12Join2
private theorem ramseyMidpoint12Join4_checked :
    ramseyCellCheck 33 (351/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Join4 = true := ramseyCellCheck_append ramseyMidpoint12Join3_checked ramseyMidpoint12Join2_checked

private theorem ramseyMidpoint12 : ramseyMaxGap 33 22 (351/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint12Join4_checked
  have h := ramseyBound_of_numericCover 33 (351/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab12 :
    ∀ u ∈ Set.Icc ((43/100) : ℝ) (179/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (43/100) (179/400)
  convert ramseyMidpoint12 using 1 <;> norm_num

private def ramseyMidpoint13Paths0 : List (RamseyCell 22) := [
  ⟨(2501/3200), [(8,1), (14,3), (11,2), (7,1), (16,4), (20,6), (18,5), (6,1), (10,2), (13,3), (5,1), (4,1), (15,4), (21,7), (9,2), (3,1), (2,1), (17,5), (19,6), (12,3), (1,1)]⟩,
  ⟨(29487/17600), [(7,1), (13,3), (21,7), (10,2), (6,1), (15,4), (19,6), (17,5), (5,1), (9,2), (12,3), (4,1), (3,1), (14,4), (20,7), (8,2), (2,1), (1,1), (16,5), (18,6), (11,3)]⟩,
  ⟨(11549/4800), [(15,4), (17,5), (10,2), (6,1), (12,3), (20,7), (9,2), (5,1), (14,4), (18,6), (16,5), (4,1), (8,2), (11,3), (21,8), (3,1), (2,1), (13,4), (19,7), (7,2), (1,1)]⟩,
  ⟨(4467/1600), [(6,1), (12,3), (18,6), (9,2), (14,4), (16,5), (5,1), (21,8), (11,3), (4,1), (8,2), (19,7), (3,1), (13,4), (17,6), (15,5), (7,2), (2,1), (10,3), (20,8), (1,1)]⟩,
  ⟨(11177/3200), [(16,5), (14,4), (21,8), (9,2), (5,1), (19,7), (11,3), (8,2), (4,1), (17,6), (13,4), (15,5), (3,1), (7,2), (20,8), (10,3), (2,1), (1,1), (18,7), (12,4), (6,2)]⟩,
  ⟨(51999/12800), [(11,3), (5,1), (17,6), (13,4), (15,5), (8,2), (20,8), (4,1), (10,3), (18,7), (7,2), (3,1), (21,9), (12,4), (16,6), (14,5), (2,1), (6,2), (9,3), (19,8), (1,1)]⟩,
  ⟨(123519/27200), [(5,1), (20,8), (15,5), (13,4), (8,2), (4,1), (18,7), (21,9), (10,3), (7,2), (3,1), (16,6), (12,4), (14,5), (19,8), (2,1), (6,2), (9,3), (1,1), (17,7), (11,4)]⟩,
  ⟨(30639/6400), [(18,7), (10,3), (4,1), (16,6), (12,4), (14,5), (7,2), (19,8), (3,1), (9,3), (17,7), (6,2), (2,1), (20,9), (11,4), (15,6), (13,5), (1,1), (5,2), (21,10), (8,3)]⟩,
  ⟨(148101/27200), [(16,6), (10,3), (4,1), (19,8), (14,5), (12,4), (7,2), (3,1), (17,7), (20,9), (9,3), (6,2), (2,1), (15,6), (11,4), (13,5), (21,10), (18,8), (1,1), (5,2), (8,3)]⟩,
  ⟨(36423/6400), [(4,1), (20,9), (7,2), (17,7), (9,3), (3,1), (15,6), (21,10), (11,4), (13,5), (6,2), (18,8), (2,1), (8,3), (16,7), (5,2), (1,1), (19,9), (10,4), (14,6), (12,5)]⟩,
  ⟨(172683/27200), [(4,1), (7,2), (21,10), (15,6), (9,3), (3,1), (18,8), (13,5), (11,4), (6,2), (2,1), (16,7), (19,9), (8,3), (5,2), (1,1), (14,6), (10,4), (12,5), (20,10), (17,8)]⟩,
  ⟨(42207/6400), [(9,3), (13,5), (11,4), (3,1), (19,9), (6,2), (16,7), (8,3), (14,6), (2,1), (20,10), (10,4), (12,5), (5,2), (17,8), (1,1), (21,11), (7,3), (15,7), (4,2), (18,9)]⟩
]
private theorem ramseyMidpoint13Paths0_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42207/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Paths0 = true := by decide +kernel

private def ramseyMidpoint13Paths1 : List (RamseyCell 22) := [
  ⟨(150249/20800), [(9,3), (11,4), (19,9), (16,7), (3,1), (6,2), (20,10), (14,6), (8,3), (17,8), (2,1), (12,5), (10,4), (21,11), (5,2), (1,1), (15,7), (18,9), (7,3), (4,2), (13,6)]⟩,
  ⟨(47991/6400), [(20,10), (6,2), (14,6), (3,1), (17,8), (21,11), (8,3), (12,5), (10,4), (2,1), (18,9), (5,2), (15,7), (7,3), (1,1), (13,6), (19,10), (9,4), (11,5), (4,2), (16,8)]⟩,
  ⟨(169047/20800), [(14,6), (21,11), (17,8), (6,2), (3,1), (12,5), (8,3), (10,4), (18,9), (15,7), (2,1), (5,2), (19,10), (13,6), (7,3), (1,1), (16,8), (11,5), (9,4), (20,11), (4,2)]⟩,
  ⟨(2151/256), [(12,5), (18,9), (8,3), (10,4), (3,1), (15,7), (19,10), (5,2), (13,6), (2,1), (16,8), (20,11), (7,3), (11,5), (9,4), (21,12), (1,1), (17,9), (4,2), (14,7), (6,3)]⟩,
  ⟨(14069/1600), [(10,4), (8,3), (15,7), (3,1), (19,10), (13,6), (5,2), (16,8), (20,11), (2,1), (11,5), (7,3), (9,4), (21,12), (17,9), (1,1), (14,7), (4,2), (12,6), (18,10), (6,3)]⟩,
  ⟨(119631/12800), [(3,1), (20,11), (16,8), (13,6), (21,12), (5,2), (11,5), (2,1), (7,3), (17,9), (9,4), (14,7), (18,10), (4,2), (1,1), (12,6), (15,8), (6,3), (19,11), (10,5), (8,4)]⟩,
  ⟨(3103/320), [(13,6), (21,12), (3,1), (11,5), (17,9), (5,2), (9,4), (7,3), (14,7), (2,1), (18,10), (12,6), (4,2), (15,8), (19,11), (1,1), (10,5), (6,3), (8,4), (20,12), (16,9)]⟩,
  ⟨(23199/2240), [(14,7), (18,10), (5,2), (9,4), (7,3), (19,11), (2,1), (15,8), (12,6), (20,12), (21,13), (4,2), (10,5), (16,9), (6,3), (1,1), (8,4), (13,7), (17,10), (3,2), (11,6)]⟩,
  ⟨(139503/12800), [(9,4), (19,11), (5,2), (7,3), (15,8), (20,12), (12,6), (2,1), (21,13), (16,9), (10,5), (4,2), (13,7), (8,4), (6,3), (17,10), (1,1), (11,6), (18,11), (14,8), (3,2)]⟩,
  ⟨(128307/11200), [(16,9), (10,5), (2,1), (13,7), (17,10), (8,4), (4,2), (6,3), (18,11), (14,8), (11,6), (1,1), (19,12), (20,13), (9,5), (3,2), (15,9), (21,14), (7,4), (5,3), (12,7)]⟩,
  ⟨(136239/11200), [(10,5), (18,11), (19,12), (2,1), (8,4), (14,8), (20,13), (4,2), (6,3), (11,6), (21,14), (15,9), (1,1), (9,5), (12,7), (16,10), (3,2), (7,4), (5,3), (17,11), (13,8)]⟩,
  ⟨(40923/3200), [(14,8), (21,14), (8,4), (2,1), (11,6), (6,3), (4,2), (15,9), (16,10), (9,5), (12,7), (1,1), (17,11), (7,4), (3,2), (5,3), (18,12), (13,8), (10,6), (19,13), (20,14)]⟩
]
private theorem ramseyMidpoint13Paths1_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (40923/3200) (⟨0, by decide⟩ : Fin 22) (42207/6400)
      ramseyMidpoint13Paths1 = true := by decide +kernel

private def ramseyMidpoint13Paths2 : List (RamseyCell 22) := [
  ⟨(21299/1600), [(11,6), (15,9), (6,3), (2,1), (4,2), (16,10), (12,7), (9,5), (17,11), (18,12), (7,4), (1,1), (13,8), (19,13), (20,14), (5,3), (3,2), (10,6), (21,15), (14,9), (8,5)]⟩,
  ⟨(4549/320), [(12,7), (18,12), (19,13), (4,2), (2,1), (9,5), (20,14), (21,15), (13,8), (7,4), (10,6), (14,9), (5,3), (1,1), (3,2), (15,10), (11,7), (8,5), (16,11), (17,12), (6,4)]⟩,
  ⟨(24191/1600), [(2,1), (14,9), (10,6), (7,4), (15,10), (16,11), (5,3), (11,7), (17,12), (18,13), (3,2), (1,1), (8,5), (19,14), (21,16), (20,15), (12,8), (6,4), (9,6), (13,9), (4,3)]⟩,
  ⟨(25637/1600), [(2,1), (16,11), (7,4), (17,12), (21,16), (18,13), (20,15), (19,14), (11,7), (5,3), (8,5), (12,8), (3,2), (1,1), (13,9), (9,6), (6,4), (14,10), (15,11), (4,3), (10,7)]⟩,
  ⟨(27083/1600), [(12,8), (8,5), (5,3), (13,9), (14,10), (3,2), (9,6), (1,1), (15,11), (6,4), (21,17), (16,12), (20,16), (17,13), (19,15), (18,14), (10,7), (4,3), (7,5), (11,8), (2,2)]⟩,
  ⟨(28529/1600), [(5,3), (16,12), (18,14), (17,13), (9,6), (3,2), (6,4), (10,7), (1,1), (11,8), (7,5), (4,3), (12,9), (13,10), (21,18), (8,6), (2,2), (14,11), (20,17), (15,12), (19,16)]⟩,
  ⟨(1199/64), [(10,7), (6,4), (3,2), (11,8), (21,18), (12,9), (1,1), (7,5), (20,17), (13,10), (4,3), (19,16), (14,11), (18,15), (15,12), (17,14), (16,13), (8,6), (2,2), (5,4), (9,7)]⟩,
  ⟨(593679/30400), [(6,4), (19,16), (12,9), (18,15), (3,2), (13,10), (17,14), (14,11), (16,13), (15,12), (7,5), (1,1), (4,3), (8,6), (9,7), (5,4), (21,19), (2,2), (10,8), (20,18), (11,9)]⟩,
  ⟨(32313/1600), [(3,2), (7,5), (8,6), (21,19), (4,3), (1,1), (9,7), (20,18), (10,8), (19,17), (5,4), (11,9), (18,16), (2,2), (12,10), (17,15), (13,11), (16,14), (14,12), (15,13), (6,5)]⟩,
  ⟨(32867/1600), [(7,5), (21,19), (3,2), (8,6), (20,18), (4,3), (9,7), (19,17), (1,1), (10,8), (18,16), (11,9), (17,15), (5,4), (12,10), (16,14), (13,11), (15,13), (14,12), (2,2), (6,5)]⟩,
  ⟨(233907/11200), [(3,2), (20,18), (8,6), (19,17), (4,3), (9,7), (1,1), (18,16), (10,8), (17,15), (11,9), (5,4), (16,14), (12,10), (15,13), (13,11), (14,12), (2,2), (6,5), (21,20), (7,6)]⟩,
  ⟨(34081/1600), [(19,17), (8,6), (18,16), (9,7), (4,3), (17,15), (10,8), (1,1), (16,14), (11,9), (15,13), (12,10), (14,12), (13,11), (5,4), (2,2), (21,20), (6,5), (20,19), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint13Paths2_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (34081/1600) (⟨0, by decide⟩ : Fin 22) (40923/3200)
      ramseyMidpoint13Paths2 = true := by decide +kernel

private def ramseyMidpoint13Paths3 : List (RamseyCell 22) := [
  ⟨(69711/3200), [(9,7), (16,14), (10,8), (15,13), (4,3), (11,9), (14,12), (12,10), (13,11), (21,20), (1,1), (5,4), (20,19), (6,5), (2,2), (19,18), (7,6), (18,17), (8,7), (3,3), (17,16)]⟩,
  ⟨(35527/1600), [(15,13), (10,8), (14,12), (11,9), (13,11), (21,20), (12,10), (4,3), (1,1), (20,19), (5,4), (19,18), (6,5), (2,2), (18,17), (7,6), (17,16), (8,7), (3,3), (16,15), (9,8)]⟩,
  ⟨(72603/3200), [(4,3), (19,18), (5,4), (1,1), (18,17), (6,5), (17,16), (2,2), (7,6), (16,15), (8,7), (21,21), (15,14), (9,8), (3,3), (14,13), (10,9), (13,12), (11,10), (12,11), (20,20)]⟩,
  ⟨(36973/1600), [(18,17), (5,4), (17,16), (1,1), (6,5), (21,21), (16,15), (7,6), (15,14), (2,2), (8,7), (14,13), (20,20), (9,8), (13,12), (10,9), (12,11), (11,10), (3,3), (19,19), (4,4)]⟩,
  ⟨(301167/12800), [(17,16), (5,4), (21,21), (16,15), (1,1), (6,5), (15,14), (7,6), (14,13), (20,20), (8,7), (2,2), (13,12), (9,8), (12,11), (10,9), (11,10), (19,19), (3,3), (18,18), (4,4)]⟩,
  ⟨(38419/1600), [(5,4), (15,14), (20,20), (6,5), (14,13), (1,1), (7,6), (13,12), (8,7), (19,19), (12,11), (9,8), (11,10), (10,9), (2,2), (18,18), (3,3), (17,17), (21,22), (4,4), (16,16)]⟩,
  ⟨(62547/2560), [(5,4), (14,13), (6,5), (19,19), (13,12), (7,6), (1,1), (12,11), (8,7), (11,10), (9,8), (10,9), (18,18), (2,2), (21,22), (17,17), (3,3), (16,16), (4,4), (20,21), (15,15)]⟩,
  ⟨(7973/320), [(6,5), (12,11), (7,6), (11,10), (18,18), (8,7), (10,9), (9,8), (1,1), (21,22), (17,17), (2,2), (16,16), (20,21), (3,3), (15,15), (4,4), (14,14), (19,20), (5,5), (13,13)]⟩,
  ⟨(284517/11200), [(8,7), (9,8), (17,17), (20,21), (1,1), (16,16), (2,2), (15,15), (19,20), (3,3), (14,14), (4,4), (13,13), (18,19), (5,5), (12,12), (21,23), (6,6), (11,11), (7,7), (10,10)]⟩,
  ⟨(41311/1600), [(20,21), (16,16), (1,1), (15,15), (2,2), (19,20), (14,14), (3,3), (13,13), (4,4), (18,19), (12,12), (5,5), (21,23), (11,11), (6,6), (10,10), (7,7), (9,9), (17,18), (8,8)]⟩,
  ⟨(294639/11200), [(15,15), (1,1), (14,14), (18,19), (21,23), (2,2), (13,13), (3,3), (12,12), (17,18), (4,4), (11,11), (20,22), (5,5), (10,10), (6,6), (9,9), (7,7), (8,8), (16,17), (19,21)]⟩,
  ⟨(42757/1600), [(14,14), (1,1), (18,19), (21,23), (13,13), (2,2), (12,12), (3,3), (17,18), (11,11), (4,4), (20,22), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (16,17), (19,21), (15,16)]⟩
]
private theorem ramseyMidpoint13Paths3_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42757/1600) (⟨0, by decide⟩ : Fin 22) (34081/1600)
      ramseyMidpoint13Paths3 = true := by decide +kernel

private def ramseyMidpoint13Paths4 : List (RamseyCell 22) := [
  ⟨(304761/11200), [(13,13), (1,1), (17,18), (20,22), (12,12), (2,2), (11,11), (3,3), (16,17), (10,10), (4,4), (9,9), (5,5), (8,8), (19,21), (6,6), (7,7), (15,16), (21,24), (18,20), (14,15)]⟩,
  ⟨(576243/20800), [(17,18), (20,22), (12,12), (1,1), (11,11), (16,17), (2,2), (19,21), (10,10), (3,3), (9,9), (4,4), (8,8), (5,5), (15,16), (7,7), (6,6), (21,24), (18,20), (14,15), (13,14)]⟩,
  ⟨(362271/12800), [(19,21), (11,11), (1,1), (10,10), (21,24), (15,16), (2,2), (9,9), (3,3), (18,20), (8,8), (4,4), (7,7), (5,5), (6,6), (14,15), (20,23), (17,19), (13,14), (12,13), (16,18)]⟩,
  ⟨(46707/1600), [(9,9), (1,1), (14,15), (20,23), (8,8), (2,2), (7,7), (3,3), (17,19), (6,6), (4,4), (5,5), (13,14), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11)]⟩,
  ⟨(48153/1600), [(7,7), (16,18), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (12,13), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20), (9,10), (8,9), (19,23), (13,15), (21,26)]⟩,
  ⟨(3977/128), [(5,5), (1,1), (4,4), (2,2), (3,3), (11,12), (17,20), (14,16), (10,11), (19,23), (21,26), (9,10), (13,15), (16,19), (8,9), (7,8), (18,22), (12,14), (20,25), (6,7), (15,18)]⟩,
  ⟨(102317/3200), [(3,3), (1,1), (2,2), (10,11), (16,19), (13,15), (9,10), (18,22), (20,25), (8,9), (12,14), (15,18), (7,8), (6,7), (17,21), (11,13), (21,27), (19,24), (5,6), (14,17), (4,5)]⟩,
  ⟨(105209/3200), [(1,1), (9,10), (15,18), (12,14), (8,9), (17,21), (21,27), (19,24), (7,8), (11,13), (14,17), (6,7), (5,6), (16,20), (10,12), (4,5), (3,4), (18,23), (20,26), (13,16), (2,3)]⟩,
  ⟨33, [(15,18), (21,27), (12,14), (17,21), (19,24), (8,9), (7,8), (14,17), (11,13), (6,7), (16,20), (20,26), (18,23), (5,6), (10,12), (13,16), (4,5), (3,4), (9,11), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint13Paths4_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (42757/1600)
      ramseyMidpoint13Paths4 = true := by decide +kernel

private def ramseyMidpoint13Join0 := ramseyMidpoint13Paths0 ++ ramseyMidpoint13Paths1
private theorem ramseyMidpoint13Join0_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (40923/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Join0 = true := ramseyCellCheck_append ramseyMidpoint13Paths0_checked ramseyMidpoint13Paths1_checked

private def ramseyMidpoint13Join1 := ramseyMidpoint13Paths2 ++ ramseyMidpoint13Paths3
private theorem ramseyMidpoint13Join1_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42757/1600) (⟨0, by decide⟩ : Fin 22) (40923/3200)
      ramseyMidpoint13Join1 = true := ramseyCellCheck_append ramseyMidpoint13Paths2_checked ramseyMidpoint13Paths3_checked

private def ramseyMidpoint13Join2 := ramseyMidpoint13Join0 ++ ramseyMidpoint13Join1
private theorem ramseyMidpoint13Join2_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42757/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Join2 = true := ramseyCellCheck_append ramseyMidpoint13Join0_checked ramseyMidpoint13Join1_checked

private def ramseyMidpoint13Join3 := ramseyMidpoint13Join2 ++ ramseyMidpoint13Paths4
private theorem ramseyMidpoint13Join3_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Join3 = true := ramseyCellCheck_append ramseyMidpoint13Join2_checked ramseyMidpoint13Paths4_checked

private theorem ramseyMidpoint13 : ramseyMaxGap 33 22 (723/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint13Join3_checked
  have h := ramseyBound_of_numericCover 33 (723/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab13 :
    ∀ u ∈ Set.Icc ((179/400) : ℝ) (73/160), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (179/400) (73/160)
  convert ramseyMidpoint13 using 1 <;> norm_num

private def ramseyMidpoint14Paths0 : List (RamseyCell 22) := [
  ⟨(1829/3200), [(8,1), (14,3), (11,2), (7,1), (20,6), (16,4), (18,5), (6,1), (10,2), (13,3), (5,1), (4,1), (21,7), (15,4), (9,2), (3,1), (2,1), (19,6), (17,5), (12,3), (1,1)]⟩,
  ⟨(34767/30400), [(11,2), (16,4), (18,5), (7,1), (13,3), (6,1), (21,7), (10,2), (15,4), (19,6), (5,1), (17,5), (9,2), (4,1), (12,3), (3,1), (2,1), (8,2), (14,4), (20,7), (1,1)]⟩,
  ⟨(22911/12800), [(13,3), (19,6), (10,2), (15,4), (17,5), (6,1), (5,1), (12,3), (9,2), (20,7), (4,1), (14,4), (18,6), (16,5), (8,2), (3,1), (11,3), (21,8), (2,1), (1,1), (7,2)]⟩,
  ⟨(13681/5440), [(6,1), (20,7), (12,3), (9,2), (5,1), (18,6), (14,4), (16,5), (21,8), (4,1), (8,2), (11,3), (3,1), (19,7), (13,4), (2,1), (7,2), (17,6), (15,5), (1,1), (10,3)]⟩,
  ⟨(87567/30400), [(6,1), (12,3), (18,6), (9,2), (14,4), (16,5), (21,8), (5,1), (11,3), (4,1), (8,2), (19,7), (13,4), (3,1), (17,6), (15,5), (7,2), (2,1), (10,3), (20,8), (1,1)]⟩,
  ⟨(112361/30400), [(5,1), (11,3), (17,6), (8,2), (13,4), (15,5), (20,8), (4,1), (3,1), (10,3), (7,2), (18,7), (21,9), (2,1), (12,4), (16,6), (14,5), (6,2), (1,1), (9,3), (19,8)]⟩,
  ⟨(118521/27200), [(15,5), (5,1), (13,4), (8,2), (4,1), (18,7), (21,9), (10,3), (7,2), (16,6), (3,1), (12,4), (14,5), (19,8), (2,1), (6,2), (9,3), (1,1), (17,7), (11,4), (20,9)]⟩,
  ⟨(50917/11200), [(8,2), (21,9), (18,7), (4,1), (10,3), (16,6), (7,2), (12,4), (14,5), (19,8), (3,1), (2,1), (9,3), (6,2), (17,7), (20,9), (1,1), (11,4), (15,6), (13,5), (5,2)]⟩,
  ⟨(143579/27200), [(16,6), (10,3), (19,8), (4,1), (14,5), (12,4), (7,2), (3,1), (17,7), (20,9), (9,3), (6,2), (2,1), (15,6), (11,4), (13,5), (21,10), (18,8), (1,1), (5,2), (8,3)]⟩,
  ⟨(12247/2240), [(10,3), (14,5), (12,4), (4,1), (7,2), (20,9), (17,7), (3,1), (9,3), (15,6), (21,10), (6,2), (11,4), (13,5), (18,8), (2,1), (1,1), (8,3), (5,2), (16,7), (19,9)]⟩,
  ⟨(168637/27200), [(4,1), (7,2), (21,10), (15,6), (9,3), (18,8), (3,1), (13,5), (11,4), (6,2), (2,1), (16,7), (19,9), (8,3), (5,2), (1,1), (14,6), (10,4), (12,5), (20,10), (17,8)]⟩,
  ⟨(71553/11200), [(7,2), (4,1), (15,6), (18,8), (9,3), (13,5), (11,4), (3,1), (6,2), (19,9), (16,7), (2,1), (8,3), (14,6), (5,2), (20,10), (10,4), (12,5), (1,1), (17,8), (21,11)]⟩
]
private theorem ramseyMidpoint14Paths0_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (71553/11200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Paths0 = true := by decide +kernel

private def ramseyMidpoint14Paths1 : List (RamseyCell 22) := [
  ⟨(146791/20800), [(9,3), (11,4), (19,9), (16,7), (3,1), (6,2), (20,10), (14,6), (8,3), (17,8), (2,1), (12,5), (21,11), (10,4), (5,2), (1,1), (15,7), (18,9), (7,3), (4,2), (13,6)]⟩,
  ⟨(81871/11200), [(11,4), (16,7), (20,10), (6,2), (3,1), (14,6), (17,8), (8,3), (21,11), (12,5), (10,4), (2,1), (5,2), (18,9), (15,7), (1,1), (7,3), (13,6), (4,2), (19,10), (9,4)]⟩,
  ⟨(102111/12800), [(21,11), (14,6), (17,8), (6,2), (3,1), (12,5), (8,3), (10,4), (18,9), (15,7), (2,1), (5,2), (19,10), (13,6), (7,3), (1,1), (16,8), (11,5), (9,4), (20,11), (4,2)]⟩,
  ⟨(92189/11200), [(6,2), (12,5), (3,1), (8,3), (18,9), (10,4), (15,7), (19,10), (5,2), (2,1), (13,6), (16,8), (7,3), (20,11), (11,5), (9,4), (1,1), (4,2), (21,12), (17,9), (14,7)]⟩,
  ⟨(37023/4160), [(15,7), (10,4), (8,3), (3,1), (19,10), (20,11), (13,6), (16,8), (5,2), (2,1), (21,12), (11,5), (7,3), (9,4), (17,9), (14,7), (1,1), (4,2), (18,10), (12,6), (6,3)]⟩,
  ⟨(58551/6400), [(16,8), (3,1), (21,12), (13,6), (5,2), (11,5), (17,9), (7,3), (9,4), (2,1), (14,7), (18,10), (4,2), (12,6), (1,1), (19,11), (15,8), (6,3), (10,5), (8,4), (20,12)]⟩,
  ⟨(204277/20800), [(3,1), (17,9), (11,5), (5,2), (14,7), (9,4), (7,3), (2,1), (18,10), (19,11), (12,6), (15,8), (4,2), (1,1), (20,12), (10,5), (6,3), (8,4), (16,9), (21,13), (13,7)]⟩,
  ⟨(22807/2240), [(14,7), (18,10), (5,2), (9,4), (7,3), (19,11), (15,8), (2,1), (12,6), (20,12), (21,13), (4,2), (10,5), (16,9), (1,1), (6,3), (8,4), (13,7), (17,10), (3,2), (11,6)]⟩,
  ⟨(3457/320), [(19,11), (9,4), (5,2), (7,3), (15,8), (20,12), (12,6), (2,1), (21,13), (16,9), (10,5), (4,2), (13,7), (8,4), (6,3), (1,1), (17,10), (18,11), (11,6), (14,8), (3,2)]⟩,
  ⟨(18043/1600), [(16,9), (10,5), (2,1), (17,10), (13,7), (8,4), (4,2), (18,11), (6,3), (14,8), (19,12), (11,6), (1,1), (20,13), (21,14), (15,9), (9,5), (3,2), (7,4), (5,3), (12,7)]⟩,
  ⟨(134671/11200), [(10,5), (18,11), (19,12), (2,1), (8,4), (14,8), (20,13), (21,14), (4,2), (6,3), (11,6), (15,9), (1,1), (9,5), (12,7), (16,10), (3,2), (7,4), (5,3), (17,11), (13,8)]⟩,
  ⟨(40363/3200), [(21,14), (14,8), (8,4), (2,1), (11,6), (6,3), (4,2), (15,9), (16,10), (9,5), (12,7), (1,1), (17,11), (7,4), (3,2), (5,3), (18,12), (13,8), (10,6), (19,13), (20,14)]⟩
]
private theorem ramseyMidpoint14Paths1_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (40363/3200) (⟨0, by decide⟩ : Fin 22) (71553/11200)
      ramseyMidpoint14Paths1 = true := by decide +kernel

private def ramseyMidpoint14Paths2 : List (RamseyCell 22) := [
  ⟨(20991/1600), [(11,6), (6,3), (2,1), (16,10), (4,2), (12,7), (17,11), (9,5), (18,12), (19,13), (13,8), (7,4), (1,1), (20,14), (21,15), (10,6), (5,3), (3,2), (14,9), (8,5), (15,10)]⟩,
  ⟨(379837/27200), [(6,3), (12,7), (18,12), (19,13), (2,1), (4,2), (9,5), (20,14), (21,15), (13,8), (7,4), (10,6), (14,9), (1,1), (5,3), (3,2), (15,10), (11,7), (8,5), (16,11), (17,12)]⟩,
  ⟨(23143/1600), [(9,5), (4,2), (2,1), (13,8), (14,9), (7,4), (10,6), (15,10), (5,3), (1,1), (3,2), (16,11), (11,7), (8,5), (17,12), (18,13), (12,8), (19,14), (20,15), (21,16), (6,4)]⟩,
  ⟨(24617/1600), [(2,1), (15,10), (10,6), (7,4), (16,11), (17,12), (11,7), (18,13), (21,16), (19,14), (20,15), (5,3), (8,5), (3,2), (1,1), (12,8), (13,9), (6,4), (9,6), (14,10), (4,3)]⟩,
  ⟨(26091/1600), [(11,7), (12,8), (5,3), (8,5), (13,9), (3,2), (1,1), (14,10), (9,6), (6,4), (15,11), (16,12), (21,17), (10,7), (17,13), (20,16), (18,14), (19,15), (4,3), (7,5), (2,2)]⟩,
  ⟨(5513/320), [(13,9), (8,5), (5,3), (14,10), (21,17), (15,11), (20,16), (9,6), (16,12), (19,15), (17,13), (18,14), (3,2), (6,4), (1,1), (10,7), (11,8), (4,3), (7,5), (12,9), (2,2)]⟩,
  ⟨(57577/3200), [(9,6), (10,7), (3,2), (6,4), (11,8), (1,1), (7,5), (12,9), (21,18), (4,3), (13,10), (20,17), (14,11), (19,16), (8,6), (15,12), (18,15), (2,2), (16,13), (17,14), (5,4)]⟩,
  ⟨(5967/320), [(10,7), (6,4), (3,2), (21,18), (11,8), (20,17), (12,9), (1,1), (7,5), (19,16), (13,10), (18,15), (14,11), (17,14), (15,12), (4,3), (16,13), (8,6), (2,2), (5,4), (9,7)]⟩,
  ⟨(248719/12800), [(6,4), (12,9), (18,15), (13,10), (3,2), (17,14), (14,11), (16,13), (15,12), (7,5), (1,1), (4,3), (8,6), (9,7), (21,19), (5,4), (2,2), (10,8), (20,18), (11,9), (19,17)]⟩,
  ⟨(31893/1600), [(3,2), (7,5), (8,6), (21,19), (1,1), (4,3), (9,7), (20,18), (10,8), (19,17), (5,4), (2,2), (11,9), (18,16), (12,10), (17,15), (13,11), (16,14), (6,5), (14,12), (15,13)]⟩,
  ⟨(420581/20800), [(3,2), (7,5), (21,19), (8,6), (1,1), (4,3), (20,18), (9,7), (19,17), (10,8), (5,4), (18,16), (11,9), (2,2), (17,15), (12,10), (16,14), (13,11), (15,13), (14,12), (6,5)]⟩,
  ⟨(231163/11200), [(3,2), (8,6), (19,17), (9,7), (4,3), (18,16), (1,1), (10,8), (17,15), (11,9), (16,14), (12,10), (15,13), (5,4), (13,11), (14,12), (2,2), (6,5), (21,20), (7,6), (20,19)]⟩
]
private theorem ramseyMidpoint14Paths2_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (231163/11200) (⟨0, by decide⟩ : Fin 22) (40363/3200)
      ramseyMidpoint14Paths2 = true := by decide +kernel

private def ramseyMidpoint14Paths3 : List (RamseyCell 22) := [
  ⟨(640361/30400), [(8,6), (18,16), (9,7), (4,3), (17,15), (10,8), (16,14), (1,1), (11,9), (15,13), (12,10), (14,12), (13,11), (5,4), (21,20), (2,2), (6,5), (20,19), (7,6), (3,3), (19,18)]⟩,
  ⟨(241481/11200), [(9,7), (16,14), (10,8), (15,13), (4,3), (11,9), (14,12), (12,10), (13,11), (21,20), (1,1), (5,4), (20,19), (6,5), (2,2), (19,18), (7,6), (18,17), (3,3), (8,7), (17,16)]⟩,
  ⟨(668367/30400), [(10,8), (14,12), (11,9), (13,11), (12,10), (4,3), (20,19), (1,1), (5,4), (19,18), (6,5), (18,17), (2,2), (7,6), (17,16), (8,7), (16,15), (3,3), (9,8), (15,14), (21,21)]⟩,
  ⟨(251799/11200), [(4,3), (19,18), (5,4), (1,1), (18,17), (6,5), (17,16), (2,2), (7,6), (16,15), (8,7), (21,21), (15,14), (9,8), (3,3), (14,13), (10,9), (13,12), (11,10), (12,11), (20,20)]⟩,
  ⟨(696373/30400), [(4,3), (18,17), (5,4), (1,1), (17,16), (6,5), (16,15), (21,21), (7,6), (2,2), (15,14), (8,7), (14,13), (9,8), (13,12), (20,20), (10,9), (12,11), (11,10), (3,3), (19,19)]⟩,
  ⟨(298703/12800), [(17,16), (5,4), (21,21), (16,15), (1,1), (6,5), (15,14), (7,6), (20,20), (14,13), (8,7), (2,2), (13,12), (9,8), (12,11), (10,9), (11,10), (19,19), (3,3), (18,18), (4,4)]⟩,
  ⟨(1525/64), [(5,4), (20,20), (15,14), (6,5), (14,13), (1,1), (7,6), (13,12), (19,19), (8,7), (12,11), (9,8), (11,10), (10,9), (2,2), (18,18), (3,3), (17,17), (21,22), (4,4), (16,16)]⟩,
  ⟨(54487/2240), [(14,13), (19,19), (6,5), (13,12), (7,6), (12,11), (8,7), (1,1), (11,10), (9,8), (10,9), (18,18), (21,22), (2,2), (17,17), (3,3), (16,16), (20,21), (4,4), (15,15), (5,5)]⟩,
  ⟨(39599/1600), [(6,5), (12,11), (7,6), (18,18), (11,10), (8,7), (10,9), (9,8), (1,1), (21,22), (17,17), (2,2), (16,16), (20,21), (3,3), (15,15), (4,4), (19,20), (14,14), (5,5), (13,13)]⟩,
  ⟨(282753/11200), [(8,7), (9,8), (17,17), (20,21), (1,1), (16,16), (2,2), (15,15), (19,20), (3,3), (14,14), (4,4), (13,13), (18,19), (5,5), (12,12), (21,23), (6,6), (11,11), (7,7), (10,10)]⟩,
  ⟨(41073/1600), [(8,7), (20,21), (16,16), (1,1), (15,15), (2,2), (19,20), (14,14), (3,3), (13,13), (4,4), (18,19), (21,23), (12,12), (5,5), (11,11), (6,6), (10,10), (7,7), (17,18), (9,9)]⟩,
  ⟨(293071/11200), [(15,15), (1,1), (14,14), (18,19), (21,23), (2,2), (13,13), (3,3), (12,12), (17,18), (4,4), (11,11), (20,22), (5,5), (10,10), (6,6), (9,9), (7,7), (8,8), (16,17), (19,21)]⟩
]
private theorem ramseyMidpoint14Paths3_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (293071/11200) (⟨0, by decide⟩ : Fin 22) (231163/11200)
      ramseyMidpoint14Paths3 = true := by decide +kernel

private def ramseyMidpoint14Paths4 : List (RamseyCell 22) := [
  ⟨(110943/4160), [(14,14), (1,1), (13,13), (17,18), (20,22), (2,2), (12,12), (3,3), (11,11), (16,17), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (19,21), (7,7), (15,16), (21,24), (18,20)]⟩,
  ⟨(303389/11200), [(13,13), (1,1), (17,18), (20,22), (12,12), (2,2), (11,11), (3,3), (16,17), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (19,21), (7,7), (15,16), (21,24), (18,20), (14,15)]⟩,
  ⟨(573877/20800), [(20,22), (17,18), (12,12), (1,1), (11,11), (2,2), (16,17), (19,21), (10,10), (3,3), (9,9), (4,4), (8,8), (5,5), (15,16), (7,7), (6,6), (21,24), (18,20), (14,15), (13,14)]⟩,
  ⟨(360479/12800), [(19,21), (11,11), (1,1), (10,10), (21,24), (15,16), (2,2), (9,9), (3,3), (18,20), (8,8), (4,4), (7,7), (5,5), (6,6), (14,15), (20,23), (17,19), (13,14), (12,13), (16,18)]⟩,
  ⟨(46259/1600), [(9,9), (20,23), (1,1), (14,15), (8,8), (2,2), (7,7), (17,19), (3,3), (6,6), (4,4), (5,5), (13,14), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21), (10,11)]⟩,
  ⟨(330999/11200), [(17,19), (8,8), (1,1), (7,7), (2,2), (13,14), (6,6), (3,3), (19,22), (5,5), (4,4), (16,18), (21,25), (12,13), (11,12), (18,21), (15,17), (10,11), (20,24), (14,16), (9,10)]⟩,
  ⟨(631781/20800), [(6,6), (1,1), (5,5), (2,2), (12,13), (4,4), (3,3), (18,21), (15,17), (20,24), (11,12), (10,11), (17,20), (14,16), (9,10), (19,23), (21,26), (8,9), (13,15), (16,19), (7,8)]⟩,
  ⟨(650943/20800), [(4,4), (1,1), (11,12), (3,3), (2,2), (17,20), (14,16), (19,23), (21,26), (10,11), (9,10), (16,19), (13,15), (8,9), (18,22), (20,25), (7,8), (12,14), (15,18), (6,7), (5,6)]⟩,
  ⟨(134021/4160), [(2,2), (1,1), (16,19), (13,15), (18,22), (20,25), (9,10), (8,9), (15,18), (12,14), (7,8), (17,21), (21,27), (19,24), (6,7), (11,13), (14,17), (5,6), (4,5), (3,4), (10,12)]⟩,
  ⟨33, [(15,18), (21,27), (12,14), (17,21), (19,24), (8,9), (7,8), (14,17), (11,13), (6,7), (16,20), (20,26), (18,23), (5,6), (10,12), (13,16), (4,5), (3,4), (2,3), (9,11), (1,2)]⟩
]
private theorem ramseyMidpoint14Paths4_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (293071/11200)
      ramseyMidpoint14Paths4 = true := by decide +kernel

private def ramseyMidpoint14Join0 := ramseyMidpoint14Paths0 ++ ramseyMidpoint14Paths1
private theorem ramseyMidpoint14Join0_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (40363/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Join0 = true := ramseyCellCheck_append ramseyMidpoint14Paths0_checked ramseyMidpoint14Paths1_checked

private def ramseyMidpoint14Join1 := ramseyMidpoint14Paths2 ++ ramseyMidpoint14Paths3
private theorem ramseyMidpoint14Join1_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (293071/11200) (⟨0, by decide⟩ : Fin 22) (40363/3200)
      ramseyMidpoint14Join1 = true := ramseyCellCheck_append ramseyMidpoint14Paths2_checked ramseyMidpoint14Paths3_checked

private def ramseyMidpoint14Join2 := ramseyMidpoint14Join0 ++ ramseyMidpoint14Join1
private theorem ramseyMidpoint14Join2_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (293071/11200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Join2 = true := ramseyCellCheck_append ramseyMidpoint14Join0_checked ramseyMidpoint14Join1_checked

private def ramseyMidpoint14Join3 := ramseyMidpoint14Join2 ++ ramseyMidpoint14Paths4
private theorem ramseyMidpoint14Join3_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Join3 = true := ramseyCellCheck_append ramseyMidpoint14Join2_checked ramseyMidpoint14Paths4_checked

private theorem ramseyMidpoint14 : ramseyMaxGap 33 22 (737/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint14Join3_checked
  have h := ramseyBound_of_numericCover 33 (737/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab14 :
    ∀ u ∈ Set.Icc ((73/160) : ℝ) (93/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (73/160) (93/200)
  convert ramseyMidpoint14 using 1 <;> norm_num

private def ramseyMidpoint15Paths0 : List (RamseyCell 22) := [
  ⟨(7763/10400), [(8,1), (14,3), (20,6), (11,2), (16,4), (18,5), (7,1), (6,1), (13,3), (21,7), (10,2), (5,1), (15,4), (19,6), (17,5), (4,1), (9,2), (12,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(24807/15200), [(7,1), (13,3), (19,6), (10,2), (15,4), (17,5), (6,1), (5,1), (12,3), (20,7), (9,2), (4,1), (14,4), (18,6), (16,5), (3,1), (8,2), (11,3), (21,8), (2,1), (1,1)]⟩,
  ⟨(39209/15200), [(6,1), (12,3), (18,6), (9,2), (14,4), (21,8), (16,5), (5,1), (4,1), (11,3), (19,7), (8,2), (3,1), (13,4), (17,6), (15,5), (2,1), (7,2), (10,3), (20,8), (1,1)]⟩,
  ⟨(18343/5600), [(9,2), (19,7), (5,1), (11,3), (17,6), (8,2), (13,4), (15,5), (20,8), (4,1), (3,1), (10,3), (7,2), (18,7), (21,9), (2,1), (12,4), (16,6), (14,5), (1,1), (6,2)]⟩,
  ⟨(8171/2080), [(17,6), (11,3), (5,1), (20,8), (15,5), (13,4), (8,2), (4,1), (18,7), (21,9), (10,3), (7,2), (3,1), (16,6), (12,4), (14,5), (2,1), (19,8), (6,2), (9,3), (1,1)]⟩,
  ⟨(6919/1600), [(5,1), (18,7), (8,2), (4,1), (16,6), (10,3), (19,8), (14,5), (7,2), (12,4), (3,1), (2,1), (17,7), (9,3), (20,9), (6,2), (1,1), (15,6), (11,4), (13,5), (21,10)]⟩,
  ⟨(50709/10400), [(8,2), (16,6), (10,3), (4,1), (19,8), (14,5), (12,4), (7,2), (3,1), (17,7), (20,9), (9,3), (2,1), (6,2), (15,6), (11,4), (13,5), (1,1), (21,10), (18,8), (5,2)]⟩,
  ⟨(5791/1120), [(10,3), (14,5), (12,4), (4,1), (7,2), (20,9), (17,7), (3,1), (9,3), (21,10), (15,6), (6,2), (11,4), (13,5), (18,8), (2,1), (1,1), (8,3), (5,2), (16,7), (19,9)]⟩,
  ⟨(80899/13600), [(4,1), (7,2), (21,10), (15,6), (18,8), (9,3), (3,1), (13,5), (11,4), (6,2), (2,1), (19,9), (16,7), (8,3), (5,2), (1,1), (14,6), (10,4), (20,10), (12,5), (17,8)]⟩,
  ⟨(102491/16800), [(4,1), (7,2), (15,6), (18,8), (9,3), (13,5), (11,4), (3,1), (6,2), (19,9), (16,7), (2,1), (8,3), (14,6), (20,10), (5,2), (1,1), (10,4), (12,5), (17,8), (21,11)]⟩,
  ⟨(70417/10400), [(4,1), (13,5), (9,3), (11,4), (19,9), (16,7), (3,1), (6,2), (20,10), (14,6), (8,3), (2,1), (17,8), (12,5), (21,11), (10,4), (5,2), (1,1), (15,7), (18,9), (7,3)]⟩,
  ⟨(39567/5600), [(20,10), (21,11), (6,2), (14,6), (3,1), (17,8), (8,3), (12,5), (10,4), (2,1), (18,9), (5,2), (15,7), (1,1), (19,10), (7,3), (13,6), (4,2), (9,4), (16,8), (11,5)]⟩
]
private theorem ramseyMidpoint15Paths0_checked :
    ramseyCellCheck 33 (379/800) (563/80) (39567/5600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Paths0 = true := by decide +kernel

private def ramseyMidpoint15Paths1 : List (RamseyCell 22) := [
  ⟨(80271/10400), [(21,11), (14,6), (17,8), (6,2), (3,1), (12,5), (8,3), (10,4), (18,9), (15,7), (2,1), (5,2), (19,10), (13,6), (7,3), (1,1), (16,8), (11,5), (20,11), (9,4), (4,2)]⟩,
  ⟨(44873/5600), [(18,9), (6,2), (12,5), (3,1), (8,3), (15,7), (10,4), (19,10), (20,11), (5,2), (13,6), (2,1), (16,8), (21,12), (7,3), (11,5), (9,4), (1,1), (17,9), (4,2), (14,7)]⟩,
  ⟨(1383/160), [(6,2), (15,7), (10,4), (8,3), (3,1), (19,10), (20,11), (13,6), (16,8), (5,2), (2,1), (21,12), (11,5), (7,3), (9,4), (17,9), (14,7), (1,1), (4,2), (18,10), (12,6)]⟩,
  ⟨(28327/3200), [(3,1), (16,8), (21,12), (13,6), (5,2), (11,5), (17,9), (2,1), (7,3), (9,4), (14,7), (18,10), (4,2), (1,1), (12,6), (19,11), (15,8), (6,3), (10,5), (8,4), (20,12)]⟩,
  ⟨(66887/7200), [(21,12), (16,8), (3,1), (13,6), (17,9), (5,2), (11,5), (2,1), (7,3), (14,7), (9,4), (18,10), (19,11), (4,2), (12,6), (1,1), (15,8), (20,12), (6,3), (10,5), (8,4)]⟩,
  ⟨(11071/1120), [(11,5), (18,10), (14,7), (5,2), (9,4), (19,11), (7,3), (2,1), (15,8), (20,12), (12,6), (21,13), (4,2), (16,9), (10,5), (1,1), (6,3), (8,4), (13,7), (17,10), (3,2)]⟩,
  ⟨(8431/800), [(19,11), (9,4), (5,2), (7,3), (20,12), (15,8), (21,13), (12,6), (2,1), (16,9), (10,5), (4,2), (13,7), (8,4), (6,3), (1,1), (17,10), (18,11), (11,6), (14,8), (3,2)]⟩,
  ⟨(9189/800), [(5,2), (16,9), (17,10), (10,5), (2,1), (13,7), (18,11), (8,4), (4,2), (6,3), (19,12), (14,8), (11,6), (1,1), (20,13), (21,14), (15,9), (9,5), (3,2), (12,7), (7,4)]⟩,
  ⟨(9947/800), [(19,12), (20,13), (21,14), (14,8), (8,4), (2,1), (11,6), (6,3), (4,2), (15,9), (16,10), (9,5), (1,1), (12,7), (17,11), (7,4), (3,2), (5,3), (18,12), (13,8), (10,6)]⟩,
  ⟨(2141/160), [(11,6), (16,10), (6,3), (2,1), (4,2), (17,11), (12,7), (9,5), (18,12), (19,13), (20,14), (21,15), (13,8), (7,4), (1,1), (10,6), (5,3), (3,2), (14,9), (15,10), (8,5)]⟩,
  ⟨(11463/800), [(9,5), (4,2), (2,1), (13,8), (14,9), (7,4), (10,6), (15,10), (5,3), (1,1), (3,2), (16,11), (11,7), (8,5), (17,12), (18,13), (19,14), (21,16), (20,15), (12,8), (6,4)]⟩,
  ⟨(12221/800), [(2,1), (15,10), (10,6), (7,4), (16,11), (17,12), (21,16), (18,13), (20,15), (19,14), (11,7), (5,3), (8,5), (3,2), (1,1), (12,8), (13,9), (6,4), (9,6), (14,10), (4,3)]⟩
]
private theorem ramseyMidpoint15Paths1_checked :
    ramseyCellCheck 33 (379/800) (563/80) (12221/800) (⟨0, by decide⟩ : Fin 22) (39567/5600)
      ramseyMidpoint15Paths1 = true := by decide +kernel

private def ramseyMidpoint15Paths2 : List (RamseyCell 22) := [
  ⟨(12979/800), [(11,7), (12,8), (5,3), (8,5), (13,9), (3,2), (1,1), (14,10), (9,6), (6,4), (15,11), (21,17), (16,12), (20,16), (17,13), (19,15), (18,14), (10,7), (4,3), (7,5), (2,2)]⟩,
  ⟨(108783/6400), [(13,9), (8,5), (21,17), (5,3), (14,10), (20,16), (15,11), (19,15), (16,12), (18,14), (17,13), (9,6), (3,2), (6,4), (1,1), (10,7), (11,8), (4,3), (7,5), (12,9), (2,2)]⟩,
  ⟨(41971/2400), [(5,3), (9,6), (3,2), (10,7), (6,4), (1,1), (11,8), (7,5), (12,9), (21,18), (4,3), (13,10), (20,17), (14,11), (19,16), (8,6), (2,2), (15,12), (18,15), (16,13), (17,14)]⟩,
  ⟨(2899/160), [(9,6), (10,7), (3,2), (6,4), (11,8), (1,1), (21,18), (12,9), (7,5), (20,17), (13,10), (4,3), (19,16), (14,11), (18,15), (15,12), (17,14), (16,13), (8,6), (2,2), (5,4)]⟩,
  ⟨(8849/480), [(10,7), (21,18), (6,4), (11,8), (20,17), (3,2), (12,9), (19,16), (13,10), (18,15), (7,5), (1,1), (14,11), (17,14), (15,12), (16,13), (4,3), (8,6), (2,2), (9,7), (5,4)]⟩,
  ⟨(166791/8800), [(20,17), (11,8), (6,4), (19,16), (12,9), (3,2), (18,15), (13,10), (17,14), (14,11), (16,13), (15,12), (7,5), (1,1), (4,3), (8,6), (9,7), (2,2), (5,4), (21,19), (10,8)]⟩,
  ⟨(46519/2400), [(13,10), (16,13), (14,11), (15,12), (3,2), (7,5), (1,1), (8,6), (21,19), (4,3), (9,7), (20,18), (5,4), (10,8), (19,17), (2,2), (11,9), (18,16), (12,10), (17,15), (6,5)]⟩,
  ⟨(205947/10400), [(3,2), (7,5), (21,19), (8,6), (1,1), (4,3), (20,18), (9,7), (19,17), (10,8), (5,4), (18,16), (2,2), (11,9), (17,15), (12,10), (16,14), (13,11), (15,13), (14,12), (6,5)]⟩,
  ⟨(340091/16800), [(3,2), (7,5), (20,18), (8,6), (19,17), (4,3), (1,1), (9,7), (18,16), (10,8), (17,15), (5,4), (11,9), (16,14), (12,10), (15,13), (13,11), (2,2), (14,12), (6,5), (21,20)]⟩,
  ⟨(315207/15200), [(3,2), (8,6), (18,16), (9,7), (17,15), (4,3), (10,8), (1,1), (16,14), (11,9), (15,13), (12,10), (14,12), (13,11), (5,4), (21,20), (2,2), (6,5), (20,19), (7,6), (19,18)]⟩,
  ⟨(118637/5600), [(9,7), (16,14), (10,8), (15,13), (4,3), (11,9), (14,12), (21,20), (12,10), (13,11), (1,1), (5,4), (20,19), (6,5), (2,2), (19,18), (7,6), (18,17), (3,3), (8,7), (17,16)]⟩,
  ⟨(51901/2400), [(9,7), (15,13), (10,8), (21,20), (14,12), (11,9), (13,11), (12,10), (4,3), (1,1), (20,19), (5,4), (19,18), (6,5), (2,2), (18,17), (7,6), (17,16), (8,7), (3,3), (16,15)]⟩
]
private theorem ramseyMidpoint15Paths2_checked :
    ramseyCellCheck 33 (379/800) (563/80) (51901/2400) (⟨0, by decide⟩ : Fin 22) (12221/800)
      ramseyMidpoint15Paths2 = true := by decide +kernel

private def ramseyMidpoint15Paths3 : List (RamseyCell 22) := [
  ⟨(10549/480), [(10,8), (13,11), (11,9), (12,10), (20,19), (4,3), (1,1), (19,18), (5,4), (18,17), (6,5), (2,2), (17,16), (7,6), (16,15), (8,7), (21,21), (3,3), (15,14), (9,8), (14,13)]⟩,
  ⟨(123943/5600), [(4,3), (19,18), (5,4), (1,1), (18,17), (6,5), (17,16), (2,2), (7,6), (16,15), (21,21), (8,7), (15,14), (9,8), (3,3), (14,13), (10,9), (13,12), (11,10), (12,11), (20,20)]⟩,
  ⟨(2167/96), [(19,18), (4,3), (18,17), (5,4), (1,1), (17,16), (6,5), (21,21), (16,15), (7,6), (2,2), (15,14), (8,7), (14,13), (9,8), (20,20), (13,12), (10,9), (12,11), (11,10), (3,3)]⟩,
  ⟨(55019/2400), [(18,17), (4,3), (17,16), (5,4), (21,21), (1,1), (16,15), (6,5), (15,14), (7,6), (20,20), (2,2), (14,13), (8,7), (13,12), (9,8), (12,11), (10,9), (11,10), (19,19), (3,3)]⟩,
  ⟨(129249/5600), [(17,16), (21,21), (5,4), (16,15), (1,1), (6,5), (15,14), (20,20), (7,6), (14,13), (8,7), (13,12), (2,2), (9,8), (12,11), (10,9), (19,19), (11,10), (3,3), (18,18), (4,4)]⟩,
  ⟨(63951/2720), [(16,15), (5,4), (20,20), (15,14), (6,5), (1,1), (14,13), (7,6), (13,12), (8,7), (19,19), (12,11), (9,8), (2,2), (11,10), (10,9), (18,18), (3,3), (17,17), (21,22), (4,4)]⟩,
  ⟨(6135/256), [(5,4), (14,13), (6,5), (19,19), (13,12), (1,1), (7,6), (12,11), (8,7), (11,10), (9,8), (10,9), (18,18), (2,2), (21,22), (17,17), (3,3), (16,16), (20,21), (4,4), (15,15)]⟩,
  ⟨(26911/1120), [(5,4), (14,13), (19,19), (6,5), (13,12), (7,6), (1,1), (12,11), (8,7), (11,10), (9,8), (10,9), (18,18), (21,22), (2,2), (17,17), (3,3), (16,16), (20,21), (4,4), (15,15)]⟩,
  ⟨(58723/2400), [(13,12), (6,5), (12,11), (18,18), (7,6), (11,10), (8,7), (10,9), (9,8), (1,1), (21,22), (17,17), (2,2), (20,21), (16,16), (3,3), (15,15), (4,4), (19,20), (14,14), (5,5)]⟩,
  ⟨(159439/6400), [(6,5), (11,10), (7,6), (10,9), (8,7), (9,8), (17,17), (1,1), (20,21), (16,16), (2,2), (15,15), (3,3), (19,20), (14,14), (4,4), (13,13), (5,5), (18,19), (12,12), (21,23)]⟩,
  ⟨(139861/5600), [(7,6), (10,9), (8,7), (9,8), (17,17), (20,21), (1,1), (16,16), (2,2), (15,15), (19,20), (3,3), (14,14), (4,4), (13,13), (18,19), (5,5), (21,23), (12,12), (6,6), (11,11)]⟩,
  ⟨(60997/2400), [(20,21), (16,16), (1,1), (19,20), (15,15), (2,2), (14,14), (3,3), (18,19), (21,23), (13,13), (4,4), (12,12), (5,5), (11,11), (17,18), (6,6), (10,10), (7,7), (9,9), (8,8)]⟩
]
private theorem ramseyMidpoint15Paths3_checked :
    ramseyCellCheck 33 (379/800) (563/80) (60997/2400) (⟨0, by decide⟩ : Fin 22) (51901/2400)
      ramseyMidpoint15Paths3 = true := by decide +kernel

private def ramseyMidpoint15Paths4 : List (RamseyCell 22) := [
  ⟨(165503/6400), [(19,20), (15,15), (1,1), (14,14), (2,2), (18,19), (21,23), (13,13), (3,3), (12,12), (4,4), (17,18), (11,11), (5,5), (20,22), (10,10), (6,6), (9,9), (7,7), (8,8), (16,17)]⟩,
  ⟨(63271/2400), [(21,23), (18,19), (14,14), (1,1), (13,13), (2,2), (17,18), (20,22), (12,12), (3,3), (11,11), (4,4), (10,10), (16,17), (5,5), (9,9), (6,6), (8,8), (7,7), (19,21), (15,16)]⟩,
  ⟨(150473/5600), [(13,13), (1,1), (17,18), (20,22), (12,12), (2,2), (11,11), (3,3), (16,17), (10,10), (4,4), (19,21), (9,9), (5,5), (8,8), (6,6), (7,7), (15,16), (21,24), (18,20), (14,15)]⟩,
  ⟨(284779/10400), [(12,12), (1,1), (16,17), (19,21), (11,11), (2,2), (10,10), (3,3), (21,24), (9,9), (15,16), (4,4), (8,8), (5,5), (7,7), (6,6), (18,20), (14,15), (20,23), (17,19), (13,14)]⟩,
  ⟨(67009/2400), [(11,11), (1,1), (21,24), (10,10), (2,2), (15,16), (9,9), (18,20), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (14,15), (20,23), (17,19), (13,14), (12,13), (19,22), (16,18)]⟩,
  ⟨(4551/160), [(10,10), (1,1), (9,9), (20,23), (2,2), (14,15), (8,8), (3,3), (7,7), (17,19), (4,4), (6,6), (5,5), (13,14), (19,22), (16,18), (12,13), (21,25), (11,12), (15,17), (18,21)]⟩,
  ⟨(23173/800), [(9,9), (14,15), (17,19), (1,1), (8,8), (2,2), (7,7), (3,3), (6,6), (13,14), (4,4), (5,5), (19,22), (21,25), (16,18), (12,13), (11,12), (18,21), (15,17), (20,24), (10,11)]⟩,
  ⟨(71557/2400), [(7,7), (16,18), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (12,13), (18,21), (15,17), (20,24), (11,12), (10,11), (17,20), (14,16), (9,10), (19,23), (8,9), (21,26), (13,15)]⟩,
  ⟨(29159/960), [(6,6), (15,17), (1,1), (5,5), (2,2), (4,4), (3,3), (11,12), (17,20), (14,16), (10,11), (19,23), (21,26), (9,10), (13,15), (16,19), (8,9), (7,8), (18,22), (12,14), (20,25)]⟩,
  ⟨(321401/10400), [(5,5), (1,1), (4,4), (2,2), (3,3), (11,12), (17,20), (14,16), (19,23), (21,26), (10,11), (9,10), (16,19), (13,15), (8,9), (18,22), (20,25), (7,8), (12,14), (15,18), (6,7)]⟩,
  ⟨(66251/2080), [(3,3), (1,1), (2,2), (10,11), (16,19), (13,15), (18,22), (20,25), (9,10), (8,9), (15,18), (12,14), (7,8), (17,21), (21,27), (19,24), (6,7), (11,13), (14,17), (5,6), (4,5)]⟩,
  ⟨(341109/10400), [(1,1), (9,10), (15,18), (21,27), (12,14), (17,21), (19,24), (8,9), (7,8), (14,17), (11,13), (6,7), (16,20), (20,26), (18,23), (5,6), (10,12), (13,16), (4,5), (3,4), (2,3)]⟩
]
private theorem ramseyMidpoint15Paths4_checked :
    ramseyCellCheck 33 (379/800) (563/80) (341109/10400) (⟨0, by decide⟩ : Fin 22) (60997/2400)
      ramseyMidpoint15Paths4 = true := by decide +kernel

private def ramseyMidpoint15Paths5 : List (RamseyCell 22) := [
  ⟨33, [(12,14), (8,9), (14,17), (7,8), (11,13), (20,26), (16,20), (18,23), (6,7), (10,12), (5,6), (13,16), (4,5), (21,28), (3,4), (15,19), (9,11), (2,3), (19,25), (1,2), (17,22)]⟩
]
private theorem ramseyMidpoint15Paths5_checked :
    ramseyCellCheck 33 (379/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (341109/10400)
      ramseyMidpoint15Paths5 = true := by decide +kernel

private def ramseyMidpoint15Join0 := ramseyMidpoint15Paths0 ++ ramseyMidpoint15Paths1
private theorem ramseyMidpoint15Join0_checked :
    ramseyCellCheck 33 (379/800) (563/80) (12221/800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Join0 = true := ramseyCellCheck_append ramseyMidpoint15Paths0_checked ramseyMidpoint15Paths1_checked

private def ramseyMidpoint15Join1 := ramseyMidpoint15Paths2 ++ ramseyMidpoint15Paths3
private theorem ramseyMidpoint15Join1_checked :
    ramseyCellCheck 33 (379/800) (563/80) (60997/2400) (⟨0, by decide⟩ : Fin 22) (12221/800)
      ramseyMidpoint15Join1 = true := ramseyCellCheck_append ramseyMidpoint15Paths2_checked ramseyMidpoint15Paths3_checked

private def ramseyMidpoint15Join2 := ramseyMidpoint15Paths4 ++ ramseyMidpoint15Paths5
private theorem ramseyMidpoint15Join2_checked :
    ramseyCellCheck 33 (379/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (60997/2400)
      ramseyMidpoint15Join2 = true := ramseyCellCheck_append ramseyMidpoint15Paths4_checked ramseyMidpoint15Paths5_checked

private def ramseyMidpoint15Join3 := ramseyMidpoint15Join0 ++ ramseyMidpoint15Join1
private theorem ramseyMidpoint15Join3_checked :
    ramseyCellCheck 33 (379/800) (563/80) (60997/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Join3 = true := ramseyCellCheck_append ramseyMidpoint15Join0_checked ramseyMidpoint15Join1_checked

private def ramseyMidpoint15Join4 := ramseyMidpoint15Join3 ++ ramseyMidpoint15Join2
private theorem ramseyMidpoint15Join4_checked :
    ramseyCellCheck 33 (379/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Join4 = true := ramseyCellCheck_append ramseyMidpoint15Join3_checked ramseyMidpoint15Join2_checked

private theorem ramseyMidpoint15 : ramseyMaxGap 33 22 (379/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint15Join4_checked
  have h := ramseyBound_of_numericCover 33 (379/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab15 :
    ∀ u ∈ Set.Icc ((93/200) : ℝ) (193/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (93/200) (193/400)
  convert ramseyMidpoint15 using 1 <;> norm_num

private def ramseyMidpoint16Paths0 : List (RamseyCell 22) := [
  ⟨(2167/3200), [(16,4), (11,2), (7,1), (21,7), (13,3), (6,1), (10,2), (19,6), (15,4), (17,5), (5,1), (9,2), (4,1), (12,3), (20,7), (3,1), (2,1), (14,4), (8,2), (1,1), (18,6)]⟩,
  ⟨(14159/10400), [(7,1), (19,6), (13,3), (10,2), (17,5), (15,4), (6,1), (5,1), (20,7), (12,3), (9,2), (4,1), (18,6), (14,4), (16,5), (3,1), (8,2), (2,1), (21,8), (11,3), (1,1)]⟩,
  ⟨(10489/5600), [(10,2), (20,7), (6,1), (12,3), (18,6), (9,2), (21,8), (14,4), (16,5), (5,1), (4,1), (11,3), (8,2), (19,7), (3,1), (13,4), (17,6), (2,1), (15,5), (7,2), (1,1)]⟩,
  ⟨(17401/7200), [(18,6), (6,1), (12,3), (21,8), (16,5), (14,4), (9,2), (5,1), (19,7), (11,3), (4,1), (8,2), (17,6), (13,4), (3,1), (15,5), (20,8), (2,1), (7,2), (10,3), (1,1)]⟩,
  ⟨(15991/5600), [(9,2), (19,7), (5,1), (11,3), (17,6), (8,2), (20,8), (13,4), (15,5), (4,1), (3,1), (10,3), (7,2), (18,7), (21,9), (2,1), (12,4), (16,6), (1,1), (14,5), (6,2)]⟩,
  ⟨(6919/2080), [(5,1), (17,6), (11,3), (20,8), (15,5), (13,4), (8,2), (4,1), (21,9), (18,7), (3,1), (10,3), (7,2), (2,1), (16,6), (12,4), (14,5), (1,1), (6,2), (19,8), (9,3)]⟩,
  ⟨(21493/5600), [(13,4), (5,1), (21,9), (8,2), (18,7), (4,1), (10,3), (16,6), (7,2), (19,8), (12,4), (14,5), (3,1), (2,1), (9,3), (6,2), (17,7), (20,9), (1,1), (11,4), (15,6)]⟩,
  ⟨(31549/7200), [(5,1), (8,2), (16,6), (4,1), (10,3), (19,8), (14,5), (12,4), (7,2), (3,1), (20,9), (17,7), (9,3), (2,1), (6,2), (15,6), (11,4), (1,1), (21,10), (13,5), (18,8)]⟩,
  ⟨(5399/1120), [(10,3), (14,5), (12,4), (4,1), (20,9), (7,2), (17,7), (3,1), (21,10), (9,3), (15,6), (6,2), (18,8), (11,4), (13,5), (2,1), (1,1), (8,3), (5,2), (16,7), (19,9)]⟩,
  ⟨(56741/10400), [(12,4), (17,7), (4,1), (7,2), (21,10), (15,6), (3,1), (9,3), (18,8), (13,5), (11,4), (6,2), (2,1), (19,9), (16,7), (8,3), (1,1), (5,2), (14,6), (20,10), (10,4)]⟩,
  ⟨(96317/16800), [(4,1), (7,2), (15,6), (18,8), (9,3), (13,5), (3,1), (11,4), (6,2), (19,9), (16,7), (2,1), (8,3), (20,10), (14,6), (5,2), (1,1), (10,4), (12,5), (17,8), (21,11)]⟩,
  ⟨(43801/7200), [(15,6), (18,8), (7,2), (4,1), (13,5), (9,3), (11,4), (19,9), (3,1), (16,7), (6,2), (20,10), (2,1), (14,6), (8,3), (17,8), (5,2), (12,5), (21,11), (10,4), (1,1)]⟩
]
private theorem ramseyMidpoint16Paths0_checked :
    ramseyCellCheck 33 (393/800) (563/80) (43801/7200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Paths0 = true := by decide +kernel

private def ramseyMidpoint16Paths1 : List (RamseyCell 22) := [
  ⟨(89567/13600), [(4,1), (19,9), (13,5), (9,3), (11,4), (16,7), (20,10), (3,1), (6,2), (14,6), (21,11), (17,8), (8,3), (2,1), (12,5), (10,4), (5,2), (18,9), (15,7), (1,1), (7,3)]⟩,
  ⟨(37999/5600), [(9,3), (11,4), (20,10), (21,11), (3,1), (6,2), (14,6), (17,8), (8,3), (12,5), (10,4), (2,1), (18,9), (5,2), (15,7), (1,1), (19,10), (7,3), (13,6), (4,2), (16,8)]⟩,
  ⟨(20521/2720), [(17,8), (14,6), (6,2), (3,1), (12,5), (18,9), (8,3), (10,4), (15,7), (19,10), (2,1), (5,2), (13,6), (20,11), (16,8), (7,3), (1,1), (11,5), (9,4), (21,12), (4,2)]⟩,
  ⟨(43501/5600), [(18,9), (6,2), (12,5), (3,1), (8,3), (15,7), (10,4), (19,10), (20,11), (2,1), (5,2), (13,6), (16,8), (21,12), (7,3), (11,5), (9,4), (1,1), (17,9), (4,2), (14,7)]⟩,
  ⟨(17479/2080), [(6,2), (10,4), (8,3), (3,1), (20,11), (16,8), (21,12), (13,6), (5,2), (2,1), (11,5), (17,9), (7,3), (9,4), (14,7), (1,1), (4,2), (18,10), (12,6), (19,11), (15,8)]⟩,
  ⟨(50089/5600), [(16,8), (3,1), (13,6), (17,9), (5,2), (11,5), (2,1), (14,7), (7,3), (9,4), (18,10), (19,11), (4,2), (1,1), (12,6), (15,8), (20,12), (6,3), (10,5), (21,13), (8,4)]⟩,
  ⟨(25801/2720), [(3,1), (11,5), (18,10), (14,7), (5,2), (9,4), (7,3), (19,11), (2,1), (15,8), (20,12), (12,6), (21,13), (4,2), (1,1), (10,5), (16,9), (6,3), (8,4), (13,7), (17,10)]⟩,
  ⟨(55591/5600), [(11,5), (14,7), (19,11), (5,2), (9,4), (7,3), (20,12), (15,8), (2,1), (21,13), (12,6), (16,9), (4,2), (10,5), (1,1), (13,7), (6,3), (8,4), (17,10), (18,11), (3,2)]⟩,
  ⟨(142367/13600), [(21,13), (9,4), (15,8), (5,2), (7,3), (12,6), (16,9), (2,1), (10,5), (17,10), (13,7), (4,2), (8,4), (6,3), (1,1), (18,11), (14,8), (19,12), (11,6), (20,13), (3,2)]⟩,
  ⟨(26371/2400), [(7,3), (5,2), (16,9), (17,10), (10,5), (2,1), (13,7), (18,11), (8,4), (4,2), (19,12), (6,3), (14,8), (20,13), (11,6), (1,1), (21,14), (15,9), (9,5), (3,2), (12,7)]⟩,
  ⟨(64399/5600), [(18,11), (13,7), (10,5), (19,12), (20,13), (2,1), (21,14), (14,8), (8,4), (4,2), (6,3), (11,6), (15,9), (1,1), (9,5), (16,10), (12,7), (3,2), (7,4), (17,11), (5,3)]⟩,
  ⟨(9611/800), [(20,13), (21,14), (14,8), (8,4), (2,1), (11,6), (6,3), (4,2), (15,9), (16,10), (9,5), (1,1), (12,7), (17,11), (7,4), (3,2), (18,12), (5,3), (13,8), (19,13), (10,6)]⟩
]
private theorem ramseyMidpoint16Paths1_checked :
    ramseyCellCheck 33 (393/800) (563/80) (9611/800) (⟨0, by decide⟩ : Fin 22) (43801/7200)
      ramseyMidpoint16Paths1 = true := by decide +kernel

private def ramseyMidpoint16Paths2 : List (RamseyCell 22) := [
  ⟨(72097/5600), [(8,4), (11,6), (16,10), (2,1), (6,3), (4,2), (17,11), (12,7), (18,12), (9,5), (19,13), (20,14), (21,15), (13,8), (1,1), (7,4), (3,2), (10,6), (5,3), (14,9), (15,10)]⟩,
  ⟨(6407/480), [(17,11), (18,12), (6,3), (12,7), (2,1), (19,13), (21,15), (20,14), (4,2), (9,5), (13,8), (7,4), (14,9), (10,6), (1,1), (5,3), (3,2), (15,10), (11,7), (16,11), (8,5)]⟩,
  ⟨(11183/800), [(9,5), (4,2), (2,1), (13,8), (14,9), (7,4), (10,6), (15,10), (5,3), (1,1), (16,11), (3,2), (11,7), (17,12), (8,5), (18,13), (21,16), (19,14), (20,15), (12,8), (6,4)]⟩,
  ⟨(83101/5600), [(4,2), (2,1), (15,10), (10,6), (7,4), (16,11), (21,16), (17,12), (20,15), (18,13), (19,14), (11,7), (5,3), (1,1), (3,2), (8,5), (12,8), (13,9), (6,4), (9,6), (14,10)]⟩,
  ⟨(36751/2400), [(2,1), (7,4), (11,7), (5,3), (12,8), (8,5), (3,2), (1,1), (13,9), (9,6), (14,10), (6,4), (15,11), (21,17), (16,12), (20,16), (4,3), (17,13), (10,7), (19,15), (18,14)]⟩,
  ⟨(2551/160), [(2,1), (7,4), (11,7), (12,8), (5,3), (8,5), (13,9), (3,2), (1,1), (14,10), (9,6), (6,4), (15,11), (21,17), (16,12), (20,16), (17,13), (19,15), (18,14), (10,7), (4,3)]⟩,
  ⟨(174269/10400), [(13,9), (21,17), (8,5), (5,3), (14,10), (20,16), (15,11), (19,15), (16,12), (18,14), (17,13), (9,6), (3,2), (1,1), (6,4), (10,7), (11,8), (4,3), (7,5), (12,9), (2,2)]⟩,
  ⟨(126509/7200), [(5,3), (9,6), (10,7), (3,2), (6,4), (1,1), (11,8), (21,18), (12,9), (20,17), (7,5), (4,3), (13,10), (19,16), (14,11), (18,15), (15,12), (17,14), (16,13), (8,6), (2,2)]⟩,
  ⟨(43213/2400), [(10,7), (21,18), (6,4), (3,2), (11,8), (20,17), (12,9), (19,16), (1,1), (13,10), (7,5), (18,15), (14,11), (17,14), (15,12), (16,13), (4,3), (8,6), (2,2), (5,4), (9,7)]⟩,
  ⟨(29723/1600), [(11,8), (19,16), (6,4), (3,2), (12,9), (18,15), (13,10), (17,14), (14,11), (16,13), (15,12), (7,5), (1,1), (4,3), (8,6), (9,7), (2,2), (21,19), (5,4), (10,8), (20,18)]⟩,
  ⟨(3619/192), [(19,16), (11,8), (6,4), (3,2), (18,15), (12,9), (17,14), (13,10), (16,13), (14,11), (15,12), (7,5), (1,1), (4,3), (8,6), (21,19), (9,7), (2,2), (5,4), (20,18), (10,8)]⟩,
  ⟨(200669/10400), [(3,2), (7,5), (21,19), (8,6), (20,18), (1,1), (4,3), (9,7), (19,17), (10,8), (18,16), (5,4), (2,2), (11,9), (17,15), (12,10), (16,14), (13,11), (15,13), (14,12), (6,5)]⟩
]
private theorem ramseyMidpoint16Paths2_checked :
    ramseyCellCheck 33 (393/800) (563/80) (200669/10400) (⟨0, by decide⟩ : Fin 22) (9611/800)
      ramseyMidpoint16Paths2 = true := by decide +kernel

private def ramseyMidpoint16Paths3 : List (RamseyCell 22) := [
  ⟨(95191/4800), [(3,2), (7,5), (20,18), (8,6), (19,17), (1,1), (4,3), (9,7), (18,16), (10,8), (17,15), (5,4), (11,9), (16,14), (12,10), (2,2), (15,13), (13,11), (14,12), (6,5), (21,20)]⟩,
  ⟨(210887/10400), [(3,2), (8,6), (18,16), (9,7), (17,15), (4,3), (1,1), (10,8), (16,14), (11,9), (15,13), (12,10), (14,12), (13,11), (5,4), (21,20), (2,2), (6,5), (20,19), (7,6), (19,18)]⟩,
  ⟨(149401/7200), [(3,2), (8,6), (17,15), (9,7), (16,14), (4,3), (10,8), (15,13), (1,1), (11,9), (14,12), (21,20), (12,10), (13,11), (5,4), (20,19), (2,2), (6,5), (19,18), (7,6), (18,17)]⟩,
  ⟨(44221/2080), [(16,14), (9,7), (21,20), (15,13), (10,8), (14,12), (11,9), (4,3), (13,11), (12,10), (20,19), (1,1), (5,4), (19,18), (6,5), (2,2), (18,17), (7,6), (17,16), (3,3), (8,7)]⟩,
  ⟨(6259/288), [(10,8), (13,11), (11,9), (20,19), (12,10), (4,3), (19,18), (1,1), (5,4), (18,17), (6,5), (2,2), (17,16), (7,6), (16,15), (21,21), (8,7), (15,14), (3,3), (9,8), (14,13)]⟩,
  ⟨(231323/10400), [(4,3), (18,17), (5,4), (1,1), (17,16), (6,5), (21,21), (16,15), (2,2), (7,6), (15,14), (8,7), (20,20), (14,13), (9,8), (13,12), (10,9), (3,3), (12,11), (11,10), (19,19)]⟩,
  ⟨(163549/7200), [(4,3), (17,16), (21,21), (5,4), (1,1), (16,15), (6,5), (15,14), (20,20), (7,6), (2,2), (14,13), (8,7), (13,12), (9,8), (12,11), (10,9), (19,19), (11,10), (3,3), (18,18)]⟩,
  ⟨(55567/2400), [(16,15), (5,4), (20,20), (15,14), (1,1), (6,5), (14,13), (7,6), (19,19), (13,12), (8,7), (2,2), (12,11), (9,8), (11,10), (10,9), (18,18), (3,3), (21,22), (17,17), (4,4)]⟩,
  ⟨(26519/1120), [(5,4), (19,19), (14,13), (6,5), (13,12), (1,1), (7,6), (12,11), (8,7), (11,10), (18,18), (9,8), (10,9), (2,2), (21,22), (17,17), (3,3), (16,16), (20,21), (4,4), (15,15)]⟩,
  ⟨(2317/96), [(5,4), (13,12), (6,5), (18,18), (12,11), (7,6), (1,1), (11,10), (8,7), (10,9), (21,22), (9,8), (17,17), (2,2), (20,21), (16,16), (3,3), (15,15), (4,4), (19,20), (14,14)]⟩,
  ⟨(138097/5600), [(6,5), (11,10), (7,6), (10,9), (8,7), (17,17), (9,8), (1,1), (20,21), (16,16), (2,2), (15,15), (19,20), (3,3), (14,14), (4,4), (13,13), (18,19), (21,23), (5,5), (12,12)]⟩,
  ⟨(60283/2400), [(7,6), (9,8), (8,7), (16,16), (1,1), (19,20), (15,15), (2,2), (14,14), (3,3), (18,19), (21,23), (13,13), (4,4), (12,12), (5,5), (17,18), (11,11), (6,6), (10,10), (20,22)]⟩
]
private theorem ramseyMidpoint16Paths3_checked :
    ramseyCellCheck 33 (393/800) (563/80) (60283/2400) (⟨0, by decide⟩ : Fin 22) (200669/10400)
      ramseyMidpoint16Paths3 = true := by decide +kernel

private def ramseyMidpoint16Paths4 : List (RamseyCell 22) := [
  ⟨(163711/6400), [(19,20), (15,15), (1,1), (14,14), (2,2), (21,23), (18,19), (13,13), (3,3), (12,12), (4,4), (17,18), (20,22), (11,11), (5,5), (10,10), (6,6), (9,9), (7,7), (8,8), (16,17)]⟩,
  ⟨(62641/2400), [(21,23), (18,19), (14,14), (1,1), (13,13), (2,2), (17,18), (20,22), (12,12), (3,3), (11,11), (4,4), (10,10), (5,5), (16,17), (9,9), (6,6), (8,8), (7,7), (19,21), (15,16)]⟩,
  ⟨(149101/5600), [(13,13), (1,1), (20,22), (17,18), (12,12), (2,2), (11,11), (3,3), (16,17), (19,21), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (7,7), (15,16), (21,24), (18,20), (14,15)]⟩,
  ⟨(282413/10400), [(12,12), (19,21), (16,17), (1,1), (11,11), (21,24), (2,2), (10,10), (15,16), (3,3), (9,9), (18,20), (4,4), (8,8), (5,5), (7,7), (6,6), (14,15), (20,23), (17,19), (13,14)]⟩,
  ⟨(465917/16800), [(11,11), (1,1), (15,16), (10,10), (18,20), (2,2), (9,9), (3,3), (8,8), (20,23), (4,4), (14,15), (7,7), (5,5), (6,6), (17,19), (13,14), (19,22), (12,13), (16,18), (21,25)]⟩,
  ⟨(67921/2400), [(10,10), (1,1), (20,23), (9,9), (2,2), (14,15), (8,8), (3,3), (17,19), (7,7), (4,4), (6,6), (5,5), (13,14), (19,22), (16,18), (21,25), (12,13), (11,12), (18,21), (15,17)]⟩,
  ⟨(23093/800), [(9,9), (1,1), (8,8), (19,22), (2,2), (7,7), (13,14), (3,3), (6,6), (21,25), (4,4), (5,5), (16,18), (12,13), (18,21), (15,17), (11,12), (20,24), (10,11), (14,16), (17,20)]⟩,
  ⟨(306269/10400), [(13,14), (16,18), (7,7), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (12,13), (18,21), (20,24), (15,17), (11,12), (10,11), (17,20), (14,16), (9,10), (19,23), (21,26), (8,9)]⟩,
  ⟨(316487/10400), [(5,5), (1,1), (4,4), (2,2), (3,3), (11,12), (17,20), (21,26), (19,23), (14,16), (10,11), (9,10), (16,19), (13,15), (8,9), (18,22), (20,25), (7,8), (12,14), (15,18), (6,7)]⟩,
  ⟨(74893/2400), [(4,4), (14,16), (1,1), (3,3), (2,2), (10,11), (16,19), (13,15), (18,22), (20,25), (9,10), (8,9), (15,18), (12,14), (7,8), (17,21), (21,27), (6,7), (19,24), (11,13), (5,6)]⟩,
  ⟨(152707/4800), [(2,2), (1,1), (13,15), (9,10), (15,18), (21,27), (12,14), (8,9), (17,21), (19,24), (7,8), (11,13), (14,17), (6,7), (5,6), (16,20), (20,26), (4,5), (10,12), (18,23), (3,4)]⟩,
  ⟨(336923/10400), [(2,2), (1,1), (9,10), (21,27), (15,18), (12,14), (19,24), (17,21), (8,9), (7,8), (14,17), (11,13), (6,7), (20,26), (16,20), (18,23), (5,6), (10,12), (4,5), (13,16), (3,4)]⟩
]
private theorem ramseyMidpoint16Paths4_checked :
    ramseyCellCheck 33 (393/800) (563/80) (336923/10400) (⟨0, by decide⟩ : Fin 22) (60283/2400)
      ramseyMidpoint16Paths4 = true := by decide +kernel

private def ramseyMidpoint16Paths5 : List (RamseyCell 22) := [
  ⟨33, [(8,9), (14,17), (20,26), (11,13), (16,20), (18,23), (7,8), (6,7), (13,16), (10,12), (21,28), (5,6), (15,19), (19,25), (4,5), (17,22), (9,11), (3,4), (2,3), (12,15), (1,2)]⟩
]
private theorem ramseyMidpoint16Paths5_checked :
    ramseyCellCheck 33 (393/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (336923/10400)
      ramseyMidpoint16Paths5 = true := by decide +kernel

private def ramseyMidpoint16Join0 := ramseyMidpoint16Paths0 ++ ramseyMidpoint16Paths1
private theorem ramseyMidpoint16Join0_checked :
    ramseyCellCheck 33 (393/800) (563/80) (9611/800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Join0 = true := ramseyCellCheck_append ramseyMidpoint16Paths0_checked ramseyMidpoint16Paths1_checked

private def ramseyMidpoint16Join1 := ramseyMidpoint16Paths2 ++ ramseyMidpoint16Paths3
private theorem ramseyMidpoint16Join1_checked :
    ramseyCellCheck 33 (393/800) (563/80) (60283/2400) (⟨0, by decide⟩ : Fin 22) (9611/800)
      ramseyMidpoint16Join1 = true := ramseyCellCheck_append ramseyMidpoint16Paths2_checked ramseyMidpoint16Paths3_checked

private def ramseyMidpoint16Join2 := ramseyMidpoint16Paths4 ++ ramseyMidpoint16Paths5
private theorem ramseyMidpoint16Join2_checked :
    ramseyCellCheck 33 (393/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (60283/2400)
      ramseyMidpoint16Join2 = true := ramseyCellCheck_append ramseyMidpoint16Paths4_checked ramseyMidpoint16Paths5_checked

private def ramseyMidpoint16Join3 := ramseyMidpoint16Join0 ++ ramseyMidpoint16Join1
private theorem ramseyMidpoint16Join3_checked :
    ramseyCellCheck 33 (393/800) (563/80) (60283/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Join3 = true := ramseyCellCheck_append ramseyMidpoint16Join0_checked ramseyMidpoint16Join1_checked

private def ramseyMidpoint16Join4 := ramseyMidpoint16Join3 ++ ramseyMidpoint16Join2
private theorem ramseyMidpoint16Join4_checked :
    ramseyCellCheck 33 (393/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Join4 = true := ramseyCellCheck_append ramseyMidpoint16Join3_checked ramseyMidpoint16Join2_checked

private theorem ramseyMidpoint16 : ramseyMaxGap 33 22 (393/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint16Join4_checked
  have h := ramseyBound_of_numericCover 33 (393/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab16 :
    ∀ u ∈ Set.Icc ((193/400) : ℝ) (1/2), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (193/400) (1/2)
  convert ramseyMidpoint16 using 1 <;> norm_num

private def ramseyMidpoint17Paths0 : List (RamseyCell 22) := [
  ⟨(343/800), [(21,7), (11,2), (7,1), (19,6), (13,3), (10,2), (6,1), (17,5), (15,4), (5,1), (9,2), (20,7), (12,3), (4,1), (3,1), (18,6), (14,4), (2,1), (16,5), (8,2), (1,1)]⟩,
  ⟨(8721/8800), [(7,1), (19,6), (13,3), (17,5), (10,2), (15,4), (6,1), (5,1), (20,7), (12,3), (9,2), (4,1), (18,6), (14,4), (3,1), (16,5), (21,8), (8,2), (2,1), (1,1), (11,3)]⟩,
  ⟨(271/192), [(10,2), (20,7), (6,1), (12,3), (18,6), (9,2), (5,1), (21,8), (14,4), (16,5), (4,1), (8,2), (11,3), (19,7), (3,1), (2,1), (13,4), (17,6), (1,1), (15,5), (7,2)]⟩,
  ⟨(2991/1600), [(10,2), (6,1), (18,6), (12,3), (21,8), (16,5), (9,2), (14,4), (5,1), (4,1), (19,7), (11,3), (8,2), (3,1), (17,6), (13,4), (2,1), (15,5), (20,8), (7,2), (1,1)]⟩,
  ⟨(11659/4800), [(14,4), (6,1), (9,2), (19,7), (5,1), (11,3), (17,6), (8,2), (4,1), (20,8), (13,4), (15,5), (3,1), (7,2), (10,3), (21,9), (18,7), (2,1), (1,1), (12,4), (16,6)]⟩,
  ⟨(1433/480), [(9,2), (17,6), (5,1), (11,3), (20,8), (15,5), (13,4), (8,2), (4,1), (21,9), (18,7), (3,1), (10,3), (7,2), (2,1), (16,6), (12,4), (14,5), (1,1), (19,8), (6,2)]⟩,
  ⟨(16543/4800), [(11,3), (15,5), (13,4), (5,1), (21,9), (8,2), (18,7), (4,1), (10,3), (16,6), (7,2), (3,1), (19,8), (12,4), (14,5), (2,1), (6,2), (9,3), (20,9), (17,7), (1,1)]⟩,
  ⟨(9607/2400), [(5,1), (8,2), (16,6), (4,1), (19,8), (10,3), (14,5), (12,4), (7,2), (3,1), (20,9), (17,7), (2,1), (9,3), (6,2), (15,6), (21,10), (1,1), (11,4), (13,5), (18,8)]⟩,
  ⟨(10669/2400), [(16,6), (10,3), (14,5), (4,1), (12,4), (20,9), (7,2), (17,7), (3,1), (21,10), (9,3), (15,6), (6,2), (2,1), (18,8), (11,4), (13,5), (1,1), (5,2), (8,3), (19,9)]⟩,
  ⟨(12049/2400), [(10,3), (12,4), (17,7), (4,1), (21,10), (7,2), (15,6), (3,1), (18,8), (9,3), (13,5), (11,4), (6,2), (2,1), (19,9), (16,7), (1,1), (8,3), (5,2), (14,6), (20,10)]⟩,
  ⟨(13111/2400), [(4,1), (7,2), (18,8), (15,6), (9,3), (13,5), (3,1), (11,4), (19,9), (6,2), (16,7), (2,1), (20,10), (8,3), (14,6), (5,2), (1,1), (17,8), (10,4), (21,11), (12,5)]⟩,
  ⟨(14491/2400), [(7,2), (4,1), (13,5), (19,9), (9,3), (11,4), (16,7), (3,1), (20,10), (6,2), (14,6), (2,1), (21,11), (17,8), (8,3), (12,5), (10,4), (5,2), (1,1), (18,9), (15,7)]⟩
]
private theorem ramseyMidpoint17Paths0_checked :
    ramseyCellCheck 33 (407/800) (563/80) (14491/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Paths0 = true := by decide +kernel

private def ramseyMidpoint17Paths1 : List (RamseyCell 22) := [
  ⟨(9211/1440), [(4,1), (9,3), (16,7), (11,4), (20,10), (21,11), (3,1), (6,2), (14,6), (17,8), (8,3), (12,5), (2,1), (10,4), (18,9), (5,2), (15,7), (1,1), (19,10), (7,3), (13,6)]⟩,
  ⟨(9671/1440), [(9,3), (21,11), (17,8), (14,6), (3,1), (6,2), (12,5), (8,3), (18,9), (10,4), (2,1), (15,7), (5,2), (19,10), (1,1), (13,6), (7,3), (16,8), (20,11), (4,2), (11,5)]⟩,
  ⟨(97931/13600), [(14,6), (6,2), (3,1), (18,9), (12,5), (8,3), (10,4), (15,7), (19,10), (2,1), (5,2), (20,11), (13,6), (16,8), (1,1), (7,3), (21,12), (11,5), (9,4), (4,2), (17,9)]⟩,
  ⟨(55681/7200), [(12,5), (6,2), (15,7), (19,10), (3,1), (10,4), (8,3), (20,11), (16,8), (13,6), (2,1), (21,12), (5,2), (11,5), (7,3), (17,9), (9,4), (1,1), (14,7), (4,2), (18,10)]⟩,
  ⟨(111769/13600), [(6,2), (10,4), (20,11), (8,3), (3,1), (21,12), (16,8), (13,6), (5,2), (2,1), (17,9), (11,5), (7,3), (9,4), (14,7), (18,10), (1,1), (4,2), (19,11), (12,6), (15,8)]⟩,
  ⟨(56319/6400), [(13,6), (3,1), (17,9), (11,5), (5,2), (14,7), (2,1), (18,10), (9,4), (7,3), (19,11), (15,8), (1,1), (12,6), (4,2), (20,12), (21,13), (10,5), (6,3), (8,4), (16,9)]⟩,
  ⟨(53239/5600), [(3,1), (11,5), (14,7), (19,11), (5,2), (9,4), (20,12), (7,3), (15,8), (21,13), (2,1), (12,6), (16,9), (4,2), (10,5), (1,1), (6,3), (13,7), (8,4), (17,10), (18,11)]⟩,
  ⟨(23869/2400), [(20,12), (21,13), (9,4), (5,2), (15,8), (7,3), (12,6), (2,1), (16,9), (10,5), (4,2), (17,10), (13,7), (1,1), (8,4), (6,3), (18,11), (14,8), (19,12), (11,6), (3,2)]⟩,
  ⟨(58937/5600), [(5,2), (12,6), (7,3), (16,9), (17,10), (2,1), (10,5), (13,7), (18,11), (4,2), (8,4), (19,12), (6,3), (1,1), (14,8), (20,13), (21,14), (11,6), (15,9), (3,2), (9,5)]⟩,
  ⟨(26311/2400), [(5,2), (17,10), (13,7), (18,11), (10,5), (2,1), (19,12), (20,13), (8,4), (21,14), (4,2), (14,8), (6,3), (11,6), (1,1), (15,9), (9,5), (3,2), (16,10), (12,7), (7,4)]⟩,
  ⟨(12927/1120), [(20,13), (21,14), (10,5), (14,8), (2,1), (8,4), (11,6), (4,2), (6,3), (15,9), (16,10), (1,1), (9,5), (12,7), (17,11), (3,2), (7,4), (18,12), (5,3), (19,13), (13,8)]⟩,
  ⟨(28753/2400), [(14,8), (8,4), (2,1), (15,9), (11,6), (6,3), (4,2), (16,10), (12,7), (17,11), (9,5), (1,1), (18,12), (19,13), (7,4), (3,2), (20,14), (21,15), (13,8), (5,3), (10,6)]⟩
]
private theorem ramseyMidpoint17Paths1_checked :
    ramseyCellCheck 33 (407/800) (563/80) (28753/2400) (⟨0, by decide⟩ : Fin 22) (14491/2400)
      ramseyMidpoint17Paths1 = true := by decide +kernel

private def ramseyMidpoint17Paths2 : List (RamseyCell 22) := [
  ⟨(70333/5600), [(8,4), (11,6), (16,10), (2,1), (6,3), (17,11), (4,2), (18,12), (12,7), (19,13), (21,15), (20,14), (9,5), (13,8), (1,1), (7,4), (10,6), (3,2), (5,3), (14,9), (15,10)]⟩,
  ⟨(6239/480), [(17,11), (18,12), (6,3), (2,1), (19,13), (21,15), (20,14), (12,7), (4,2), (9,5), (13,8), (7,4), (1,1), (14,9), (10,6), (5,3), (3,2), (15,10), (11,7), (16,11), (8,5)]⟩,
  ⟨(76031/5600), [(6,3), (9,5), (2,1), (4,2), (13,8), (14,9), (7,4), (10,6), (15,10), (1,1), (5,3), (16,11), (3,2), (17,12), (11,7), (21,16), (18,13), (20,15), (19,14), (8,5), (12,8)]⟩,
  ⟨(33637/2400), [(4,2), (2,1), (14,9), (15,10), (10,6), (7,4), (16,11), (21,16), (17,12), (20,15), (18,13), (19,14), (5,3), (11,7), (1,1), (3,2), (8,5), (12,8), (6,4), (13,9), (9,6)]⟩,
  ⟨(81729/5600), [(4,2), (15,10), (2,1), (21,16), (16,11), (10,6), (20,15), (17,12), (19,14), (18,13), (7,4), (11,7), (5,3), (8,5), (1,1), (3,2), (12,8), (13,9), (6,4), (9,6), (14,10)]⟩,
  ⟨(36079/2400), [(10,6), (2,1), (7,4), (11,7), (5,3), (12,8), (8,5), (3,2), (1,1), (13,9), (9,6), (14,10), (6,4), (15,11), (21,17), (16,12), (20,16), (4,3), (17,13), (19,15), (18,14)]⟩,
  ⟨(89197/5600), [(2,1), (11,7), (12,8), (5,3), (8,5), (13,9), (21,17), (14,10), (3,2), (1,1), (20,16), (15,11), (9,6), (19,15), (16,12), (18,14), (17,13), (6,4), (10,7), (4,3), (7,5)]⟩,
  ⟨(18561/1120), [(20,16), (13,9), (8,5), (19,15), (14,10), (5,3), (18,14), (15,11), (17,13), (16,12), (9,6), (3,2), (1,1), (6,4), (10,7), (11,8), (4,3), (7,5), (21,18), (12,9), (2,2)]⟩,
  ⟨(40963/2400), [(5,3), (9,6), (3,2), (10,7), (6,4), (1,1), (21,18), (11,8), (7,5), (20,17), (12,9), (4,3), (19,16), (13,10), (18,15), (14,11), (2,2), (17,14), (15,12), (16,13), (8,6)]⟩,
  ⟨(42079/2400), [(5,3), (9,6), (10,7), (3,2), (21,18), (6,4), (11,8), (1,1), (20,17), (12,9), (19,16), (7,5), (13,10), (4,3), (18,15), (14,11), (17,14), (15,12), (16,13), (8,6), (2,2)]⟩,
  ⟨(8681/480), [(20,17), (10,7), (6,4), (19,16), (11,8), (3,2), (18,15), (12,9), (17,14), (13,10), (1,1), (16,13), (14,11), (15,12), (7,5), (4,3), (8,6), (2,2), (21,19), (9,7), (5,4)]⟩,
  ⟨(17591/960), [(19,16), (11,8), (6,4), (18,15), (3,2), (12,9), (17,14), (13,10), (16,13), (14,11), (15,12), (7,5), (1,1), (4,3), (8,6), (21,19), (9,7), (2,2), (5,4), (20,18), (10,8)]⟩
]
private theorem ramseyMidpoint17Paths2_checked :
    ramseyCellCheck 33 (407/800) (563/80) (17591/960) (⟨0, by decide⟩ : Fin 22) (28753/2400)
      ramseyMidpoint17Paths2 = true := by decide +kernel

private def ramseyMidpoint17Paths3 : List (RamseyCell 22) := [
  ⟨(1207/64), [(12,9), (16,13), (6,4), (13,10), (15,12), (14,11), (3,2), (7,5), (21,19), (1,1), (4,3), (8,6), (20,18), (9,7), (19,17), (5,4), (2,2), (10,8), (18,16), (11,9), (17,15)]⟩,
  ⟨(92839/4800), [(3,2), (7,5), (20,18), (8,6), (19,17), (1,1), (4,3), (9,7), (18,16), (10,8), (17,15), (5,4), (11,9), (16,14), (2,2), (12,10), (15,13), (13,11), (14,12), (6,5), (21,20)]⟩,
  ⟨(31803/1600), [(3,2), (7,5), (19,17), (8,6), (18,16), (4,3), (1,1), (9,7), (17,15), (10,8), (16,14), (11,9), (15,13), (5,4), (12,10), (14,12), (13,11), (21,20), (2,2), (6,5), (20,19)]⟩,
  ⟨(97723/4800), [(3,2), (8,6), (17,15), (9,7), (16,14), (4,3), (10,8), (15,13), (21,20), (1,1), (11,9), (14,12), (12,10), (13,11), (5,4), (20,19), (2,2), (6,5), (19,18), (7,6), (18,17)]⟩,
  ⟨(43311/2080), [(16,14), (21,20), (9,7), (15,13), (10,8), (14,12), (11,9), (4,3), (13,11), (12,10), (20,19), (1,1), (5,4), (19,18), (6,5), (2,2), (18,17), (7,6), (17,16), (3,3), (8,7)]⟩,
  ⟨(119239/5600), [(9,7), (14,12), (10,8), (20,19), (13,11), (11,9), (12,10), (4,3), (1,1), (19,18), (5,4), (18,17), (6,5), (2,2), (17,16), (7,6), (21,21), (16,15), (8,7), (3,3), (15,14)]⟩,
  ⟨(329371/15200), [(10,8), (12,10), (11,9), (19,18), (4,3), (1,1), (18,17), (5,4), (17,16), (6,5), (21,21), (2,2), (16,15), (7,6), (15,14), (8,7), (20,20), (3,3), (14,13), (9,8), (13,12)]⟩,
  ⟨(227137/10400), [(4,3), (18,17), (5,4), (1,1), (17,16), (21,21), (6,5), (16,15), (2,2), (7,6), (15,14), (20,20), (8,7), (14,13), (9,8), (13,12), (10,9), (3,3), (12,11), (11,10), (19,19)]⟩,
  ⟨(124937/5600), [(18,17), (4,3), (21,21), (17,16), (5,4), (1,1), (16,15), (6,5), (20,20), (15,14), (7,6), (2,2), (14,13), (8,7), (13,12), (9,8), (12,11), (19,19), (10,9), (11,10), (3,3)]⟩,
  ⟨(10937/480), [(4,3), (16,15), (20,20), (5,4), (1,1), (15,14), (6,5), (14,13), (7,6), (19,19), (13,12), (8,7), (2,2), (12,11), (9,8), (11,10), (10,9), (18,18), (3,3), (21,22), (17,17)]⟩,
  ⟨(237719/10400), [(16,15), (20,20), (5,4), (15,14), (1,1), (6,5), (14,13), (19,19), (7,6), (13,12), (8,7), (12,11), (9,8), (2,2), (11,10), (10,9), (18,18), (21,22), (3,3), (17,17), (4,4)]⟩,
  ⟨(26127/1120), [(15,14), (5,4), (19,19), (14,13), (6,5), (1,1), (13,12), (7,6), (12,11), (8,7), (11,10), (18,18), (9,8), (10,9), (2,2), (21,22), (17,17), (3,3), (20,21), (16,16), (4,4)]⟩
]
private theorem ramseyMidpoint17Paths3_checked :
    ramseyCellCheck 33 (407/800) (563/80) (26127/1120) (⟨0, by decide⟩ : Fin 22) (17591/960)
      ramseyMidpoint17Paths3 = true := by decide +kernel

private def ramseyMidpoint17Paths4 : List (RamseyCell 22) := [
  ⟨(57127/2400), [(5,4), (13,12), (6,5), (18,18), (12,11), (21,22), (7,6), (1,1), (11,10), (8,7), (10,9), (9,8), (17,17), (2,2), (20,21), (16,16), (3,3), (15,15), (19,20), (4,4), (14,14)]⟩,
  ⟨(248301/10400), [(5,4), (13,12), (18,18), (6,5), (21,22), (12,11), (7,6), (11,10), (1,1), (8,7), (10,9), (9,8), (17,17), (20,21), (2,2), (16,16), (3,3), (15,15), (19,20), (4,4), (14,14)]⟩,
  ⟨(136333/5600), [(12,11), (6,5), (11,10), (7,6), (10,9), (17,17), (8,7), (9,8), (1,1), (20,21), (16,16), (2,2), (19,20), (15,15), (3,3), (14,14), (4,4), (18,19), (21,23), (13,13), (5,5)]⟩,
  ⟨(59569/2400), [(6,5), (20,21), (10,9), (7,6), (9,8), (8,7), (16,16), (1,1), (19,20), (15,15), (2,2), (14,14), (3,3), (21,23), (18,19), (13,13), (4,4), (12,12), (5,5), (17,18), (11,11)]⟩,
  ⟨(142031/5600), [(19,20), (15,15), (1,1), (21,23), (18,19), (14,14), (2,2), (13,13), (3,3), (17,18), (20,22), (12,12), (4,4), (11,11), (5,5), (10,10), (6,6), (9,9), (16,17), (7,7), (8,8)]⟩,
  ⟨(62011/2400), [(21,23), (18,19), (14,14), (1,1), (13,13), (2,2), (20,22), (17,18), (12,12), (3,3), (11,11), (4,4), (16,17), (10,10), (5,5), (19,21), (9,9), (6,6), (8,8), (7,7), (15,16)]⟩,
  ⟨(147729/5600), [(20,22), (17,18), (13,13), (1,1), (12,12), (2,2), (16,17), (19,21), (11,11), (3,3), (10,10), (4,4), (21,24), (9,9), (5,5), (8,8), (15,16), (6,6), (7,7), (18,20), (14,15)]⟩,
  ⟨(408571/15200), [(12,12), (19,21), (1,1), (16,17), (11,11), (21,24), (2,2), (10,10), (3,3), (15,16), (9,9), (4,4), (18,20), (8,8), (5,5), (7,7), (6,6), (14,15), (20,23), (17,19), (13,14)]⟩,
  ⟨(131911/4800), [(11,11), (18,20), (1,1), (15,16), (10,10), (2,2), (9,9), (20,23), (3,3), (8,8), (14,15), (4,4), (7,7), (5,5), (6,6), (17,19), (13,14), (19,22), (16,18), (21,25), (12,13)]⟩,
  ⟨(67291/2400), [(20,23), (10,10), (1,1), (9,9), (14,15), (2,2), (17,19), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (13,14), (19,22), (21,25), (16,18), (12,13), (11,12), (18,21), (15,17)]⟩,
  ⟨(434971/15200), [(9,9), (1,1), (8,8), (19,22), (21,25), (2,2), (7,7), (13,14), (3,3), (6,6), (4,4), (5,5), (16,18), (12,13), (18,21), (15,17), (20,24), (11,12), (10,11), (17,20), (14,16)]⟩,
  ⟨(28151/960), [(16,18), (7,7), (1,1), (6,6), (2,2), (18,21), (5,5), (3,3), (4,4), (12,13), (20,24), (15,17), (11,12), (17,20), (10,11), (14,16), (19,23), (21,26), (9,10), (13,15), (8,9)]⟩
]
private theorem ramseyMidpoint17Paths4_checked :
    ramseyCellCheck 33 (407/800) (563/80) (28151/960) (⟨0, by decide⟩ : Fin 22) (26127/1120)
      ramseyMidpoint17Paths4 = true := by decide +kernel

private def ramseyMidpoint17Paths5 : List (RamseyCell 22) := [
  ⟨(311573/10400), [(6,6), (15,17), (1,1), (5,5), (2,2), (4,4), (3,3), (11,12), (17,20), (21,26), (19,23), (14,16), (10,11), (9,10), (16,19), (13,15), (8,9), (18,22), (20,25), (7,8), (12,14)]⟩,
  ⟨(24301/800), [(5,5), (19,23), (1,1), (11,12), (4,4), (2,2), (3,3), (14,16), (10,11), (16,19), (13,15), (9,10), (20,25), (18,22), (8,9), (12,14), (15,18), (7,8), (6,7), (21,27), (17,21)]⟩,
  ⟨(64431/2080), [(5,5), (1,1), (14,16), (4,4), (2,2), (3,3), (10,11), (16,19), (20,25), (18,22), (13,15), (9,10), (8,9), (15,18), (12,14), (7,8), (21,27), (17,21), (19,24), (6,7), (11,13)]⟩,
  ⟨(5023/160), [(3,3), (1,1), (2,2), (13,15), (9,10), (21,27), (15,18), (12,14), (8,9), (19,24), (17,21), (7,8), (11,13), (14,17), (6,7), (5,6), (20,26), (16,20), (4,5), (18,23), (10,12)]⟩,
  ⟨(332737/10400), [(3,3), (1,1), (2,2), (9,10), (21,27), (15,18), (19,24), (17,21), (12,14), (8,9), (7,8), (14,17), (11,13), (6,7), (20,26), (16,20), (18,23), (5,6), (10,12), (4,5), (13,16)]⟩,
  ⟨(25929/800), [(1,1), (12,14), (8,9), (20,26), (14,17), (11,13), (7,8), (18,23), (16,20), (6,7), (10,12), (21,28), (13,16), (5,6), (4,5), (19,25), (15,19), (3,4), (17,22), (9,11), (2,3)]⟩,
  ⟨(290167/8800), [(1,1), (8,9), (20,26), (14,17), (18,23), (11,13), (16,20), (7,8), (6,7), (21,28), (13,16), (10,12), (5,6), (19,25), (15,19), (4,5), (17,22), (9,11), (3,4), (2,3), (12,15)]⟩,
  ⟨33, [(8,9), (14,17), (18,23), (16,20), (11,13), (7,8), (21,28), (13,16), (6,7), (10,12), (19,25), (15,19), (5,6), (17,22), (4,5), (9,11), (12,15), (3,4), (2,3), (20,27), (1,2)]⟩
]
private theorem ramseyMidpoint17Paths5_checked :
    ramseyCellCheck 33 (407/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (28151/960)
      ramseyMidpoint17Paths5 = true := by decide +kernel

private def ramseyMidpoint17Join0 := ramseyMidpoint17Paths0 ++ ramseyMidpoint17Paths1
private theorem ramseyMidpoint17Join0_checked :
    ramseyCellCheck 33 (407/800) (563/80) (28753/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Join0 = true := ramseyCellCheck_append ramseyMidpoint17Paths0_checked ramseyMidpoint17Paths1_checked

private def ramseyMidpoint17Join1 := ramseyMidpoint17Paths2 ++ ramseyMidpoint17Paths3
private theorem ramseyMidpoint17Join1_checked :
    ramseyCellCheck 33 (407/800) (563/80) (26127/1120) (⟨0, by decide⟩ : Fin 22) (28753/2400)
      ramseyMidpoint17Join1 = true := ramseyCellCheck_append ramseyMidpoint17Paths2_checked ramseyMidpoint17Paths3_checked

private def ramseyMidpoint17Join2 := ramseyMidpoint17Paths4 ++ ramseyMidpoint17Paths5
private theorem ramseyMidpoint17Join2_checked :
    ramseyCellCheck 33 (407/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (26127/1120)
      ramseyMidpoint17Join2 = true := ramseyCellCheck_append ramseyMidpoint17Paths4_checked ramseyMidpoint17Paths5_checked

private def ramseyMidpoint17Join3 := ramseyMidpoint17Join0 ++ ramseyMidpoint17Join1
private theorem ramseyMidpoint17Join3_checked :
    ramseyCellCheck 33 (407/800) (563/80) (26127/1120) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Join3 = true := ramseyCellCheck_append ramseyMidpoint17Join0_checked ramseyMidpoint17Join1_checked

private def ramseyMidpoint17Join4 := ramseyMidpoint17Join3 ++ ramseyMidpoint17Join2
private theorem ramseyMidpoint17Join4_checked :
    ramseyCellCheck 33 (407/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Join4 = true := ramseyCellCheck_append ramseyMidpoint17Join3_checked ramseyMidpoint17Join2_checked

private theorem ramseyMidpoint17 : ramseyMaxGap 33 22 (407/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint17Join4_checked
  have h := ramseyBound_of_numericCover 33 (407/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab17 :
    ∀ u ∈ Set.Icc ((1/2) : ℝ) (207/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1/2) (207/400)
  convert ramseyMidpoint17 using 1 <;> norm_num

private def ramseyMidpoint18Paths0 : List (RamseyCell 22) := [
  ⟨(1231/2400), [(11,2), (19,6), (7,1), (13,3), (17,5), (15,4), (10,2), (6,1), (20,7), (5,1), (12,3), (9,2), (4,1), (18,6), (14,4), (16,5), (21,8), (3,1), (2,1), (8,2), (1,1)]⟩,
  ⟨(5393/5600), [(13,3), (17,5), (7,1), (15,4), (10,2), (20,7), (6,1), (12,3), (18,6), (5,1), (9,2), (21,8), (14,4), (16,5), (4,1), (3,1), (8,2), (11,3), (19,7), (2,1), (1,1)]⟩,
  ⟨(3529/2400), [(10,2), (6,1), (18,6), (21,8), (12,3), (16,5), (9,2), (14,4), (5,1), (4,1), (19,7), (11,3), (8,2), (3,1), (17,6), (2,1), (13,4), (15,5), (1,1), (20,8), (7,2)]⟩,
  ⟨(11287/5600), [(12,3), (16,5), (6,1), (14,4), (9,2), (19,7), (5,1), (11,3), (17,6), (4,1), (8,2), (20,8), (13,4), (15,5), (3,1), (2,1), (7,2), (10,3), (21,9), (18,7), (1,1)]⟩,
  ⟨(6283/2400), [(6,1), (9,2), (17,6), (20,8), (5,1), (11,3), (15,5), (13,4), (8,2), (4,1), (21,9), (18,7), (3,1), (10,3), (7,2), (2,1), (16,6), (12,4), (14,5), (19,8), (1,1)]⟩,
  ⟨(17181/5600), [(11,3), (15,5), (5,1), (21,9), (13,4), (8,2), (18,7), (4,1), (10,3), (16,6), (3,1), (7,2), (19,8), (12,4), (14,5), (2,1), (1,1), (6,2), (9,3), (20,9), (17,7)]⟩,
  ⟨(8809/2400), [(5,1), (8,2), (16,6), (19,8), (4,1), (10,3), (14,5), (12,4), (7,2), (3,1), (20,9), (17,7), (2,1), (9,3), (6,2), (21,10), (15,6), (1,1), (11,4), (13,5), (18,8)]⟩,
  ⟨(9577/2400), [(5,1), (8,2), (19,8), (16,6), (10,3), (4,1), (14,5), (12,4), (20,9), (7,2), (17,7), (3,1), (21,10), (9,3), (2,1), (15,6), (6,2), (18,8), (11,4), (13,5), (1,1)]⟩,
  ⟨(6527/1440), [(20,9), (14,5), (10,3), (12,4), (4,1), (17,7), (21,10), (7,2), (3,1), (15,6), (18,8), (9,3), (6,2), (13,5), (2,1), (11,4), (19,9), (1,1), (16,7), (5,2), (8,3)]⟩,
  ⟨(12103/2400), [(4,1), (7,2), (18,8), (15,6), (9,3), (3,1), (13,5), (11,4), (19,9), (6,2), (16,7), (2,1), (20,10), (8,3), (1,1), (14,6), (5,2), (17,8), (21,11), (10,4), (12,5)]⟩,
  ⟨(40213/7200), [(15,6), (4,1), (7,2), (19,9), (13,5), (9,3), (11,4), (3,1), (16,7), (20,10), (6,2), (2,1), (21,11), (14,6), (17,8), (8,3), (5,2), (12,5), (1,1), (10,4), (18,9)]⟩,
  ⟨(43879/7200), [(4,1), (20,10), (16,7), (9,3), (11,4), (21,11), (3,1), (6,2), (17,8), (14,6), (8,3), (12,5), (2,1), (10,4), (18,9), (5,2), (15,7), (1,1), (19,10), (7,3), (13,6)]⟩
]
private theorem ramseyMidpoint18Paths0_checked :
    ramseyCellCheck 33 (421/800) (563/80) (43879/7200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Paths0 = true := by decide +kernel

private def ramseyMidpoint18Paths1 : List (RamseyCell 22) := [
  ⟨(58903/8800), [(9,3), (17,8), (14,6), (3,1), (6,2), (18,9), (12,5), (8,3), (10,4), (2,1), (15,7), (19,10), (5,2), (1,1), (20,11), (13,6), (16,8), (7,3), (21,12), (11,5), (4,2)]⟩,
  ⟨(3431/480), [(18,9), (6,2), (12,5), (19,10), (3,1), (15,7), (8,3), (10,4), (20,11), (21,12), (2,1), (16,8), (5,2), (13,6), (7,3), (11,5), (1,1), (17,9), (9,4), (4,2), (14,7)]⟩,
  ⟨(43581/5600), [(19,10), (12,5), (15,7), (6,2), (20,11), (10,4), (3,1), (8,3), (21,12), (16,8), (13,6), (5,2), (2,1), (17,9), (11,5), (7,3), (9,4), (1,1), (14,7), (18,10), (4,2)]⟩,
  ⟨(39643/4800), [(16,8), (8,3), (3,1), (13,6), (17,9), (5,2), (11,5), (18,10), (2,1), (14,7), (7,3), (9,4), (19,11), (20,12), (1,1), (15,8), (4,2), (12,6), (21,13), (6,3), (10,5)]⟩,
  ⟨(41599/4800), [(13,6), (3,1), (17,9), (18,10), (11,5), (5,2), (14,7), (2,1), (9,4), (7,3), (19,11), (20,12), (15,8), (21,13), (12,6), (1,1), (4,2), (10,5), (16,9), (6,3), (8,4)]⟩,
  ⟨(28943/3200), [(18,10), (3,1), (14,7), (11,5), (19,11), (20,12), (5,2), (9,4), (21,13), (7,3), (15,8), (2,1), (12,6), (16,9), (4,2), (1,1), (10,5), (6,3), (13,7), (17,10), (8,4)]⟩,
  ⟨(9167/960), [(3,1), (21,13), (9,4), (15,8), (5,2), (7,3), (12,6), (2,1), (16,9), (17,10), (10,5), (4,2), (13,7), (1,1), (8,4), (6,3), (18,11), (19,12), (14,8), (20,13), (11,6)]⟩,
  ⟨(56781/5600), [(9,4), (5,2), (12,6), (7,3), (16,9), (17,10), (2,1), (10,5), (13,7), (18,11), (4,2), (19,12), (8,4), (6,3), (20,13), (1,1), (14,8), (21,14), (11,6), (15,9), (3,2)]⟩,
  ⟨(110913/10400), [(7,3), (5,2), (17,10), (18,11), (13,7), (19,12), (10,5), (2,1), (20,13), (21,14), (8,4), (14,8), (4,2), (6,3), (11,6), (1,1), (15,9), (16,10), (9,5), (3,2), (12,7)]⟩,
  ⟨(2507/224), [(13,7), (20,13), (21,14), (10,5), (14,8), (2,1), (8,4), (4,2), (11,6), (6,3), (15,9), (16,10), (1,1), (9,5), (12,7), (17,11), (3,2), (18,12), (7,4), (5,3), (19,13)]⟩,
  ⟨(121859/10400), [(14,8), (15,9), (8,4), (2,1), (11,6), (6,3), (4,2), (16,10), (17,11), (12,7), (18,12), (9,5), (1,1), (19,13), (21,15), (20,14), (7,4), (13,8), (3,2), (5,3), (10,6)]⟩,
  ⟨(68569/5600), [(8,4), (11,6), (16,10), (2,1), (17,11), (6,3), (4,2), (18,12), (12,7), (19,13), (21,15), (20,14), (9,5), (13,8), (1,1), (7,4), (3,2), (10,6), (5,3), (14,9), (15,10)]⟩
]
private theorem ramseyMidpoint18Paths1_checked :
    ramseyCellCheck 33 (421/800) (563/80) (68569/5600) (⟨0, by decide⟩ : Fin 22) (43879/7200)
      ramseyMidpoint18Paths1 = true := by decide +kernel

private def ramseyMidpoint18Paths2 : List (RamseyCell 22) := [
  ⟨(26561/2080), [(18,12), (20,14), (19,13), (6,3), (12,7), (2,1), (4,2), (9,5), (13,8), (14,9), (7,4), (1,1), (10,6), (5,3), (3,2), (15,10), (16,11), (11,7), (17,12), (8,5), (21,16)]⟩,
  ⟨(74463/5600), [(6,3), (2,1), (4,2), (9,5), (13,8), (14,9), (7,4), (10,6), (15,10), (1,1), (5,3), (16,11), (3,2), (17,12), (21,16), (11,7), (18,13), (20,15), (19,14), (8,5), (12,8)]⟩,
  ⟨(143751/10400), [(9,5), (4,2), (2,1), (14,9), (15,10), (10,6), (21,16), (16,11), (7,4), (20,15), (17,12), (19,14), (18,13), (5,3), (11,7), (1,1), (3,2), (8,5), (12,8), (13,9), (6,4)]⟩,
  ⟨(242369/16800), [(15,10), (4,2), (20,15), (2,1), (16,11), (19,14), (17,12), (10,6), (18,13), (7,4), (11,7), (5,3), (1,1), (8,5), (3,2), (12,8), (13,9), (6,4), (9,6), (14,10), (21,17)]⟩,
  ⟨(84461/5600), [(2,1), (7,4), (11,7), (12,8), (5,3), (8,5), (13,9), (21,17), (3,2), (1,1), (14,10), (20,16), (15,11), (9,6), (19,15), (16,12), (18,14), (6,4), (17,13), (10,7), (4,3)]⟩,
  ⟨(37933/2400), [(2,1), (12,8), (21,17), (13,9), (8,5), (5,3), (20,16), (14,10), (19,15), (15,11), (18,14), (3,2), (16,12), (17,13), (9,6), (1,1), (6,4), (10,7), (4,3), (11,8), (7,5)]⟩,
  ⟨(44541/2720), [(14,10), (18,14), (8,5), (15,11), (17,13), (16,12), (5,3), (9,6), (3,2), (6,4), (1,1), (10,7), (11,8), (21,18), (4,3), (7,5), (12,9), (20,17), (13,10), (19,16), (2,2)]⟩,
  ⟨(40459/2400), [(5,3), (9,6), (3,2), (10,7), (21,18), (6,4), (1,1), (11,8), (20,17), (12,9), (19,16), (7,5), (4,3), (13,10), (18,15), (14,11), (17,14), (15,12), (16,13), (2,2), (8,6)]⟩,
  ⟨(152469/8800), [(5,3), (9,6), (21,18), (10,7), (3,2), (20,17), (6,4), (11,8), (19,16), (1,1), (12,9), (18,15), (13,10), (7,5), (17,14), (14,11), (16,13), (15,12), (4,3), (8,6), (2,2)]⟩,
  ⟨(17087/960), [(20,17), (10,7), (19,16), (6,4), (11,8), (3,2), (18,15), (12,9), (17,14), (13,10), (1,1), (16,13), (14,11), (15,12), (7,5), (4,3), (8,6), (2,2), (21,19), (9,7), (5,4)]⟩,
  ⟨(161731/8800), [(11,8), (17,14), (12,9), (16,13), (6,4), (13,10), (15,12), (14,11), (3,2), (7,5), (21,19), (1,1), (4,3), (8,6), (20,18), (9,7), (19,17), (2,2), (5,4), (10,8), (18,16)]⟩,
  ⟨(286451/15200), [(6,4), (21,19), (3,2), (7,5), (20,18), (1,1), (8,6), (4,3), (19,17), (9,7), (18,16), (10,8), (5,4), (2,2), (17,15), (11,9), (16,14), (12,10), (15,13), (13,11), (14,12)]⟩
]
private theorem ramseyMidpoint18Paths2_checked :
    ramseyCellCheck 33 (421/800) (563/80) (286451/15200) (⟨0, by decide⟩ : Fin 22) (68569/5600)
      ramseyMidpoint18Paths2 = true := by decide +kernel

private def ramseyMidpoint18Paths3 : List (RamseyCell 22) := [
  ⟨(170993/8800), [(3,2), (7,5), (19,17), (8,6), (18,16), (1,1), (4,3), (9,7), (17,15), (10,8), (16,14), (11,9), (15,13), (5,4), (12,10), (14,12), (13,11), (21,20), (2,2), (6,5), (20,19)]⟩,
  ⟨(302449/15200), [(7,5), (3,2), (18,16), (8,6), (17,15), (9,7), (4,3), (1,1), (16,14), (10,8), (21,20), (15,13), (11,9), (14,12), (12,10), (13,11), (5,4), (20,19), (2,2), (6,5), (19,18)]⟩,
  ⟨(277733/13600), [(3,2), (8,6), (21,20), (16,14), (9,7), (15,13), (10,8), (4,3), (14,12), (11,9), (13,11), (12,10), (20,19), (1,1), (5,4), (19,18), (2,2), (6,5), (18,17), (7,6), (17,16)]⟩,
  ⟨(116887/5600), [(15,13), (9,7), (14,12), (20,19), (10,8), (13,11), (11,9), (12,10), (4,3), (1,1), (19,18), (5,4), (18,17), (6,5), (2,2), (17,16), (7,6), (21,21), (16,15), (3,3), (8,7)]⟩,
  ⟨(51277/2400), [(13,11), (10,8), (12,10), (11,9), (19,18), (4,3), (1,1), (18,17), (5,4), (17,16), (21,21), (6,5), (2,2), (16,15), (7,6), (15,14), (20,20), (8,7), (3,3), (14,13), (9,8)]⟩,
  ⟨(292047/13600), [(4,3), (18,17), (1,1), (5,4), (21,21), (17,16), (6,5), (16,15), (2,2), (7,6), (20,20), (15,14), (8,7), (14,13), (9,8), (3,3), (13,12), (10,9), (12,11), (11,10), (19,19)]⟩,
  ⟨(122781/5600), [(18,17), (4,3), (21,21), (17,16), (5,4), (1,1), (16,15), (6,5), (20,20), (15,14), (2,2), (7,6), (14,13), (8,7), (13,12), (19,19), (9,8), (12,11), (10,9), (11,10), (3,3)]⟩,
  ⟨(53803/2400), [(4,3), (16,15), (20,20), (5,4), (1,1), (15,14), (6,5), (14,13), (19,19), (7,6), (13,12), (2,2), (8,7), (12,11), (9,8), (11,10), (10,9), (18,18), (3,3), (21,22), (17,17)]⟩,
  ⟨(306361/13600), [(4,3), (20,20), (16,15), (5,4), (15,14), (1,1), (6,5), (19,19), (14,13), (7,6), (13,12), (8,7), (2,2), (12,11), (9,8), (11,10), (10,9), (18,18), (21,22), (3,3), (17,17)]⟩,
  ⟨(146927/6400), [(4,3), (15,14), (5,4), (19,19), (14,13), (1,1), (6,5), (13,12), (7,6), (12,11), (8,7), (18,18), (11,10), (9,8), (10,9), (2,2), (21,22), (17,17), (3,3), (20,21), (16,16)]⟩,
  ⟨(56329/2400), [(14,13), (5,4), (13,12), (18,18), (6,5), (21,22), (12,11), (1,1), (7,6), (11,10), (8,7), (10,9), (9,8), (17,17), (2,2), (20,21), (16,16), (3,3), (15,15), (19,20), (4,4)]⟩,
  ⟨(208041/8800), [(18,18), (5,4), (13,12), (6,5), (12,11), (7,6), (11,10), (1,1), (17,17), (8,7), (10,9), (9,8), (20,21), (2,2), (16,16), (19,20), (3,3), (15,15), (4,4), (14,14), (21,23)]⟩
]
private theorem ramseyMidpoint18Paths3_checked :
    ramseyCellCheck 33 (421/800) (563/80) (208041/8800) (⟨0, by decide⟩ : Fin 22) (286451/15200)
      ramseyMidpoint18Paths3 = true := by decide +kernel

private def ramseyMidpoint18Paths4 : List (RamseyCell 22) := [
  ⟨(115747/4800), [(12,11), (6,5), (17,17), (11,10), (20,21), (7,6), (10,9), (8,7), (9,8), (1,1), (16,16), (19,20), (2,2), (15,15), (3,3), (14,14), (21,23), (18,19), (4,4), (13,13), (5,5)]⟩,
  ⟨(217303/8800), [(7,6), (9,8), (8,7), (16,16), (19,20), (1,1), (15,15), (21,23), (2,2), (18,19), (14,14), (3,3), (13,13), (4,4), (17,18), (20,22), (12,12), (5,5), (11,11), (6,6), (10,10)]⟩,
  ⟨(120799/4800), [(15,15), (21,23), (18,19), (1,1), (14,14), (2,2), (13,13), (20,22), (17,18), (3,3), (12,12), (4,4), (11,11), (5,5), (16,17), (10,10), (19,21), (6,6), (9,9), (7,7), (8,8)]⟩,
  ⟨(45313/1760), [(14,14), (20,22), (1,1), (17,18), (13,13), (2,2), (12,12), (3,3), (16,17), (19,21), (11,11), (4,4), (10,10), (5,5), (21,24), (9,9), (6,6), (8,8), (7,7), (15,16), (18,20)]⟩,
  ⟨(125851/4800), [(13,13), (1,1), (12,12), (19,21), (16,17), (2,2), (11,11), (21,24), (3,3), (10,10), (4,4), (15,16), (9,9), (18,20), (5,5), (8,8), (6,6), (7,7), (14,15), (20,23), (17,19)]⟩,
  ⟨(42759/1600), [(12,12), (16,17), (21,24), (1,1), (11,11), (2,2), (15,16), (10,10), (18,20), (3,3), (9,9), (4,4), (8,8), (20,23), (5,5), (7,7), (6,6), (14,15), (17,19), (13,14), (19,22)]⟩,
  ⟨(130903/4800), [(11,11), (18,20), (1,1), (15,16), (10,10), (2,2), (20,23), (9,9), (3,3), (8,8), (14,15), (4,4), (7,7), (5,5), (17,19), (6,6), (13,14), (19,22), (21,25), (16,18), (12,13)]⟩,
  ⟨(22253/800), [(15,16), (20,23), (10,10), (1,1), (9,9), (2,2), (14,15), (17,19), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (19,22), (13,14), (21,25), (16,18), (12,13), (18,21), (11,12)]⟩,
  ⟨(45399/1600), [(9,9), (19,22), (21,25), (1,1), (8,8), (2,2), (13,14), (7,7), (3,3), (16,18), (6,6), (4,4), (5,5), (12,13), (18,21), (20,24), (15,17), (11,12), (10,11), (17,20), (14,16)]⟩,
  ⟨(209857/7200), [(8,8), (1,1), (7,7), (18,21), (20,24), (2,2), (6,6), (3,3), (5,5), (12,13), (4,4), (15,17), (11,12), (17,20), (21,26), (14,16), (19,23), (10,11), (9,10), (16,19), (13,15)]⟩,
  ⟨(23937/800), [(6,6), (1,1), (5,5), (2,2), (4,4), (21,26), (3,3), (17,20), (11,12), (19,23), (14,16), (10,11), (16,19), (9,10), (13,15), (20,25), (18,22), (8,9), (7,8), (12,14), (15,18)]⟩,
  ⟨(63521/2080), [(5,5), (11,12), (1,1), (4,4), (2,2), (14,16), (3,3), (10,11), (16,19), (20,25), (18,22), (13,15), (9,10), (8,9), (15,18), (12,14), (21,27), (7,8), (17,21), (19,24), (6,7)]⟩
]
private theorem ramseyMidpoint18Paths4_checked :
    ramseyCellCheck 33 (421/800) (563/80) (63521/2080) (⟨0, by decide⟩ : Fin 22) (208041/8800)
      ramseyMidpoint18Paths4 = true := by decide +kernel

private def ramseyMidpoint18Paths5 : List (RamseyCell 22) := [
  ⟨(24779/800), [(4,4), (1,1), (3,3), (2,2), (20,25), (16,19), (10,11), (18,22), (13,15), (9,10), (21,27), (15,18), (8,9), (12,14), (19,24), (17,21), (7,8), (6,7), (11,13), (14,17), (5,6)]⟩,
  ⟨(328551/10400), [(3,3), (1,1), (21,27), (2,2), (9,10), (15,18), (19,24), (17,21), (12,14), (8,9), (7,8), (14,17), (11,13), (20,26), (6,7), (16,20), (18,23), (5,6), (10,12), (4,5), (13,16)]⟩,
  ⟨(25621/800), [(2,2), (1,1), (19,24), (15,18), (9,10), (17,21), (12,14), (8,9), (20,26), (14,17), (7,8), (11,13), (18,23), (16,20), (6,7), (5,6), (10,12), (21,28), (13,16), (4,5), (3,4)]⟩,
  ⟨(15581/480), [(1,1), (12,14), (20,26), (8,9), (14,17), (18,23), (16,20), (11,13), (7,8), (21,28), (6,7), (13,16), (10,12), (5,6), (19,25), (15,19), (17,22), (4,5), (3,4), (9,11), (2,3)]⟩,
  ⟨(184299/5600), [(14,17), (18,23), (8,9), (16,20), (11,13), (21,28), (7,8), (13,16), (19,25), (6,7), (10,12), (15,19), (17,22), (5,6), (4,5), (9,11), (12,15), (20,27), (3,4), (2,3), (1,2)]⟩,
  ⟨33, [(8,9), (16,20), (21,28), (11,13), (7,8), (19,25), (13,16), (6,7), (10,12), (17,22), (15,19), (5,6), (4,5), (9,11), (20,27), (12,15), (3,4), (2,3), (1,2), (18,24), (14,18)]⟩
]
private theorem ramseyMidpoint18Paths5_checked :
    ramseyCellCheck 33 (421/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (63521/2080)
      ramseyMidpoint18Paths5 = true := by decide +kernel

private def ramseyMidpoint18Join0 := ramseyMidpoint18Paths0 ++ ramseyMidpoint18Paths1
private theorem ramseyMidpoint18Join0_checked :
    ramseyCellCheck 33 (421/800) (563/80) (68569/5600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Join0 = true := ramseyCellCheck_append ramseyMidpoint18Paths0_checked ramseyMidpoint18Paths1_checked

private def ramseyMidpoint18Join1 := ramseyMidpoint18Paths2 ++ ramseyMidpoint18Paths3
private theorem ramseyMidpoint18Join1_checked :
    ramseyCellCheck 33 (421/800) (563/80) (208041/8800) (⟨0, by decide⟩ : Fin 22) (68569/5600)
      ramseyMidpoint18Join1 = true := ramseyCellCheck_append ramseyMidpoint18Paths2_checked ramseyMidpoint18Paths3_checked

private def ramseyMidpoint18Join2 := ramseyMidpoint18Paths4 ++ ramseyMidpoint18Paths5
private theorem ramseyMidpoint18Join2_checked :
    ramseyCellCheck 33 (421/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (208041/8800)
      ramseyMidpoint18Join2 = true := ramseyCellCheck_append ramseyMidpoint18Paths4_checked ramseyMidpoint18Paths5_checked

private def ramseyMidpoint18Join3 := ramseyMidpoint18Join0 ++ ramseyMidpoint18Join1
private theorem ramseyMidpoint18Join3_checked :
    ramseyCellCheck 33 (421/800) (563/80) (208041/8800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Join3 = true := ramseyCellCheck_append ramseyMidpoint18Join0_checked ramseyMidpoint18Join1_checked

private def ramseyMidpoint18Join4 := ramseyMidpoint18Join3 ++ ramseyMidpoint18Join2
private theorem ramseyMidpoint18Join4_checked :
    ramseyCellCheck 33 (421/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Join4 = true := ramseyCellCheck_append ramseyMidpoint18Join3_checked ramseyMidpoint18Join2_checked

private theorem ramseyMidpoint18 : ramseyMaxGap 33 22 (421/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint18Join4_checked
  have h := ramseyBound_of_numericCover 33 (421/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab18 :
    ∀ u ∈ Set.Icc ((207/400) : ℝ) (107/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (207/400) (107/200)
  convert ramseyMidpoint18 using 1 <;> norm_num

private def ramseyMidpoint19Paths0 : List (RamseyCell 22) := [
  ⟨(757/2080), [(7,1), (13,3), (17,5), (15,4), (10,2), (20,7), (6,1), (5,1), (12,3), (18,6), (9,2), (21,8), (4,1), (14,4), (16,5), (3,1), (8,2), (2,1), (11,3), (1,1), (19,7)]⟩,
  ⟨(653/800), [(17,5), (13,3), (7,1), (15,4), (20,7), (10,2), (6,1), (18,6), (21,8), (12,3), (5,1), (9,2), (16,5), (14,4), (4,1), (3,1), (19,7), (8,2), (11,3), (2,1), (1,1)]⟩,
  ⟨(247/192), [(10,2), (21,8), (18,6), (6,1), (12,3), (16,5), (14,4), (9,2), (19,7), (5,1), (4,1), (11,3), (17,6), (8,2), (20,8), (3,1), (13,4), (15,5), (2,1), (1,1), (7,2)]⟩,
  ⟨(1523/800), [(16,5), (12,3), (14,4), (6,1), (19,7), (9,2), (5,1), (17,6), (20,8), (11,3), (4,1), (8,2), (15,5), (13,4), (3,1), (21,9), (18,7), (2,1), (7,2), (10,3), (1,1)]⟩,
  ⟨(2279/960), [(6,1), (9,2), (20,8), (17,6), (5,1), (11,3), (15,5), (21,9), (13,4), (8,2), (18,7), (4,1), (3,1), (10,3), (16,6), (7,2), (19,8), (2,1), (12,4), (14,5), (1,1)]⟩,
  ⟨(3209/1120), [(17,6), (9,2), (15,5), (21,9), (11,3), (5,1), (13,4), (18,7), (8,2), (4,1), (16,6), (10,3), (3,1), (19,8), (7,2), (14,5), (12,4), (2,1), (1,1), (20,9), (6,2)]⟩,
  ⟨(3323/960), [(5,1), (8,2), (19,8), (16,6), (4,1), (10,3), (14,5), (12,4), (20,9), (7,2), (3,1), (17,7), (21,10), (2,1), (9,3), (6,2), (15,6), (1,1), (18,8), (11,4), (13,5)]⟩,
  ⟨(3263/800), [(5,1), (8,2), (20,9), (14,5), (10,3), (12,4), (4,1), (17,7), (21,10), (7,2), (3,1), (15,6), (18,8), (9,3), (2,1), (6,2), (13,5), (11,4), (1,1), (19,9), (16,7)]⟩,
  ⟨(4367/960), [(17,7), (10,3), (12,4), (4,1), (7,2), (18,8), (15,6), (3,1), (9,3), (13,5), (11,4), (19,9), (6,2), (2,1), (16,7), (20,10), (1,1), (8,3), (5,2), (14,6), (21,11)]⟩,
  ⟨(4133/800), [(18,8), (15,6), (4,1), (7,2), (19,9), (13,5), (9,3), (3,1), (11,4), (16,7), (20,10), (6,2), (2,1), (21,11), (14,6), (17,8), (8,3), (1,1), (5,2), (12,5), (10,4)]⟩,
  ⟨(5411/960), [(7,2), (4,1), (13,5), (20,10), (16,7), (9,3), (11,4), (21,11), (3,1), (6,2), (17,8), (14,6), (2,1), (8,3), (12,5), (10,4), (18,9), (5,2), (1,1), (15,7), (19,10)]⟩,
  ⟨(16951/2720), [(21,11), (4,1), (11,4), (9,3), (17,8), (14,6), (3,1), (6,2), (18,9), (12,5), (8,3), (2,1), (10,4), (15,7), (19,10), (5,2), (1,1), (20,11), (13,6), (16,8), (7,3)]⟩
]
private theorem ramseyMidpoint19Paths0_checked :
    ramseyCellCheck 33 (87/160) (563/80) (16951/2720) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint19Paths0 = true := by decide +kernel

private def ramseyMidpoint19Paths1 : List (RamseyCell 22) := [
  ⟨(1291/192), [(14,6), (18,9), (6,2), (3,1), (12,5), (19,10), (15,7), (8,3), (10,4), (20,11), (2,1), (5,2), (21,12), (16,8), (13,6), (1,1), (7,3), (11,5), (9,4), (17,9), (4,2)]⟩,
  ⟨(19909/2720), [(19,10), (12,5), (6,2), (15,7), (20,11), (3,1), (10,4), (8,3), (21,12), (16,8), (13,6), (2,1), (5,2), (17,9), (11,5), (7,3), (1,1), (9,4), (14,7), (18,10), (4,2)]⟩,
  ⟨(7559/960), [(10,4), (16,8), (8,3), (3,1), (13,6), (17,9), (5,2), (11,5), (18,10), (2,1), (14,7), (7,3), (9,4), (19,11), (20,12), (1,1), (15,8), (21,13), (4,2), (12,6), (6,3)]⟩,
  ⟨(8051/960), [(8,3), (13,6), (3,1), (17,9), (18,10), (11,5), (5,2), (14,7), (2,1), (19,11), (9,4), (7,3), (20,12), (21,13), (15,8), (12,6), (1,1), (4,2), (16,9), (10,5), (6,3)]⟩,
  ⟨(8603/960), [(14,7), (3,1), (11,5), (20,12), (21,13), (5,2), (9,4), (15,8), (7,3), (2,1), (12,6), (16,9), (4,2), (10,5), (1,1), (17,10), (13,7), (6,3), (8,4), (18,11), (19,12)]⟩,
  ⟨(1819/192), [(3,1), (15,8), (9,4), (5,2), (7,3), (12,6), (2,1), (16,9), (17,10), (10,5), (4,2), (13,7), (1,1), (18,11), (8,4), (6,3), (19,12), (20,13), (14,8), (21,14), (11,6)]⟩,
  ⟨(9647/960), [(9,4), (16,9), (12,6), (5,2), (7,3), (17,10), (18,11), (2,1), (13,7), (10,5), (19,12), (20,13), (21,14), (4,2), (8,4), (14,8), (6,3), (1,1), (11,6), (15,9), (3,2)]⟩,
  ⟨(10139/960), [(17,10), (7,3), (5,2), (18,11), (19,12), (13,7), (20,13), (21,14), (10,5), (2,1), (14,8), (8,4), (4,2), (6,3), (11,6), (1,1), (15,9), (16,10), (9,5), (3,2), (12,7)]⟩,
  ⟨(10691/960), [(10,5), (14,8), (2,1), (8,4), (15,9), (11,6), (4,2), (6,3), (16,10), (17,11), (1,1), (12,7), (9,5), (18,12), (19,13), (21,15), (20,14), (3,2), (7,4), (13,8), (5,3)]⟩,
  ⟨(9413/800), [(14,8), (15,9), (8,4), (2,1), (11,6), (16,10), (6,3), (4,2), (17,11), (18,12), (12,7), (19,13), (21,15), (20,14), (9,5), (1,1), (13,8), (7,4), (3,2), (5,3), (10,6)]⟩,
  ⟨(2347/192), [(8,4), (17,11), (21,15), (18,12), (20,14), (19,13), (2,1), (6,3), (12,7), (4,2), (9,5), (13,8), (1,1), (7,4), (14,9), (10,6), (3,2), (5,3), (15,10), (16,11), (11,7)]⟩,
  ⟨(22807/1760), [(12,7), (6,3), (2,1), (4,2), (9,5), (13,8), (14,9), (7,4), (10,6), (15,10), (1,1), (5,3), (3,2), (16,11), (21,16), (17,12), (20,15), (11,7), (18,13), (19,14), (8,5)]⟩
]
private theorem ramseyMidpoint19Paths1_checked :
    ramseyCellCheck 33 (87/160) (563/80) (22807/1760) (⟨0, by decide⟩ : Fin 22) (16951/2720)
      ramseyMidpoint19Paths1 = true := by decide +kernel

private def ramseyMidpoint19Paths2 : List (RamseyCell 22) := [
  ⟨(27913/2080), [(9,5), (4,2), (2,1), (14,9), (15,10), (21,16), (10,6), (16,11), (7,4), (20,15), (17,12), (19,14), (18,13), (5,3), (1,1), (11,7), (3,2), (8,5), (12,8), (13,9), (6,4)]⟩,
  ⟨(15797/1120), [(21,16), (15,10), (4,2), (2,1), (20,15), (16,11), (19,14), (17,12), (18,13), (10,6), (7,4), (11,7), (5,3), (1,1), (3,2), (8,5), (12,8), (13,9), (6,4), (9,6), (14,10)]⟩,
  ⟨(16363/1120), [(2,1), (7,4), (11,7), (12,8), (5,3), (8,5), (3,2), (13,9), (1,1), (21,17), (14,10), (20,16), (9,6), (15,11), (19,15), (6,4), (16,12), (18,14), (17,13), (10,7), (4,3)]⟩,
  ⟨(19427/1280), [(2,1), (7,4), (11,7), (12,8), (21,17), (5,3), (8,5), (13,9), (20,16), (14,10), (19,15), (3,2), (1,1), (15,11), (18,14), (16,12), (17,13), (9,6), (6,4), (10,7), (4,3)]⟩,
  ⟨(17581/1120), [(20,16), (13,9), (19,15), (8,5), (14,10), (18,14), (5,3), (15,11), (17,13), (16,12), (9,6), (3,2), (1,1), (6,4), (10,7), (11,8), (4,3), (21,18), (7,5), (2,2), (12,9)]⟩,
  ⟨(20819/1280), [(14,10), (17,13), (15,11), (16,12), (8,5), (5,3), (9,6), (3,2), (1,1), (6,4), (10,7), (21,18), (11,8), (20,17), (4,3), (7,5), (12,9), (19,16), (13,10), (2,2), (18,15)]⟩,
  ⟨(29539/1760), [(5,3), (9,6), (21,18), (10,7), (3,2), (20,17), (6,4), (1,1), (11,8), (19,16), (12,9), (18,15), (7,5), (13,10), (17,14), (4,3), (14,11), (16,13), (15,12), (8,6), (2,2)]⟩,
  ⟨(22211/1280), [(5,3), (9,6), (20,17), (10,7), (19,16), (3,2), (6,4), (11,8), (18,15), (12,9), (1,1), (17,14), (13,10), (16,13), (14,11), (15,12), (7,5), (4,3), (8,6), (21,19), (2,2)]⟩,
  ⟨(36961/2080), [(10,7), (18,15), (11,8), (17,14), (6,4), (12,9), (3,2), (16,13), (13,10), (15,12), (14,11), (1,1), (7,5), (21,19), (4,3), (8,6), (20,18), (9,7), (2,2), (5,4), (19,17)]⟩,
  ⟨(20471/1120), [(17,14), (11,8), (16,13), (12,9), (6,4), (15,12), (13,10), (14,11), (3,2), (21,19), (7,5), (1,1), (4,3), (20,18), (8,6), (19,17), (9,7), (2,2), (5,4), (18,16), (10,8)]⟩,
  ⟨(45091/2400), [(21,19), (6,4), (3,2), (20,18), (7,5), (1,1), (19,17), (8,6), (4,3), (18,16), (9,7), (17,15), (10,8), (5,4), (2,2), (16,14), (11,9), (15,13), (12,10), (14,12), (13,11)]⟩,
  ⟨(33367/1760), [(3,2), (7,5), (19,17), (8,6), (18,16), (1,1), (4,3), (9,7), (17,15), (10,8), (16,14), (11,9), (15,13), (5,4), (21,20), (12,10), (14,12), (2,2), (13,11), (6,5), (20,19)]⟩
]
private theorem ramseyMidpoint19Paths2_checked :
    ramseyCellCheck 33 (87/160) (563/80) (33367/1760) (⟨0, by decide⟩ : Fin 22) (22807/1760)
      ramseyMidpoint19Paths2 = true := by decide +kernel

private def ramseyMidpoint19Paths3 : List (RamseyCell 22) := [
  ⟨(59479/3040), [(3,2), (7,5), (18,16), (8,6), (17,15), (4,3), (1,1), (9,7), (16,14), (21,20), (10,8), (15,13), (11,9), (14,12), (12,10), (13,11), (5,4), (20,19), (2,2), (6,5), (19,18)]⟩,
  ⟨(35281/1760), [(3,2), (17,15), (8,6), (21,20), (16,14), (9,7), (15,13), (4,3), (10,8), (1,1), (14,12), (11,9), (13,11), (20,19), (12,10), (5,4), (19,18), (2,2), (6,5), (18,17), (7,6)]⟩,
  ⟨(3943/192), [(15,13), (20,19), (9,7), (14,12), (10,8), (13,11), (11,9), (12,10), (4,3), (19,18), (1,1), (5,4), (18,17), (6,5), (2,2), (17,16), (21,21), (7,6), (16,15), (3,3), (8,7)]⟩,
  ⟨(7439/352), [(10,8), (12,10), (19,18), (11,9), (4,3), (18,17), (1,1), (5,4), (21,21), (17,16), (6,5), (2,2), (16,15), (7,6), (20,20), (15,14), (8,7), (14,13), (3,3), (9,8), (13,12)]⟩,
  ⟨(5527/256), [(18,17), (21,21), (4,3), (17,16), (1,1), (5,4), (16,15), (20,20), (6,5), (15,14), (2,2), (7,6), (14,13), (19,19), (8,7), (13,12), (9,8), (12,11), (10,9), (11,10), (3,3)]⟩,
  ⟨(9203/416), [(17,16), (4,3), (20,20), (16,15), (5,4), (1,1), (15,14), (6,5), (19,19), (14,13), (7,6), (2,2), (13,12), (8,7), (12,11), (9,8), (11,10), (10,9), (18,18), (21,22), (3,3)]⟩,
  ⟨(25343/1120), [(4,3), (15,14), (5,4), (19,19), (14,13), (1,1), (6,5), (13,12), (7,6), (18,18), (12,11), (8,7), (21,22), (11,10), (9,8), (2,2), (10,9), (17,17), (3,3), (20,21), (16,16)]⟩,
  ⟨(55531/2400), [(14,13), (5,4), (13,12), (18,18), (21,22), (6,5), (1,1), (12,11), (7,6), (11,10), (8,7), (10,9), (9,8), (17,17), (2,2), (20,21), (16,16), (3,3), (15,15), (19,20), (4,4)]⟩,
  ⟨(26561/1120), [(5,4), (12,11), (6,5), (17,17), (11,10), (7,6), (20,21), (10,9), (8,7), (1,1), (9,8), (16,16), (2,2), (19,20), (15,15), (3,3), (14,14), (21,23), (18,19), (4,4), (13,13)]⟩,
  ⟨(58141/2400), [(11,10), (6,5), (10,9), (7,6), (9,8), (8,7), (16,16), (1,1), (19,20), (15,15), (2,2), (21,23), (14,14), (18,19), (3,3), (13,13), (4,4), (12,12), (17,18), (20,22), (5,5)]⟩,
  ⟨(31667/1280), [(9,8), (7,6), (19,20), (8,7), (15,15), (1,1), (21,23), (18,19), (14,14), (2,2), (13,13), (3,3), (20,22), (17,18), (12,12), (4,4), (11,11), (5,5), (10,10), (6,6), (16,17)]⟩,
  ⟨(60751/2400), [(18,19), (14,14), (1,1), (20,22), (13,13), (17,18), (2,2), (12,12), (3,3), (11,11), (4,4), (16,17), (19,21), (10,10), (5,5), (9,9), (6,6), (21,24), (8,8), (7,7), (15,16)]⟩
]
private theorem ramseyMidpoint19Paths3_checked :
    ramseyCellCheck 33 (87/160) (563/80) (60751/2400) (⟨0, by decide⟩ : Fin 22) (33367/1760)
      ramseyMidpoint19Paths3 = true := by decide +kernel

private def ramseyMidpoint19Paths4 : List (RamseyCell 22) := [
  ⟨(45379/1760), [(20,22), (17,18), (13,13), (1,1), (12,12), (2,2), (19,21), (16,17), (11,11), (3,3), (21,24), (10,10), (4,4), (9,9), (5,5), (15,16), (8,8), (6,6), (18,20), (7,7), (14,15)]⟩,
  ⟨(42143/1600), [(19,21), (12,12), (16,17), (21,24), (1,1), (11,11), (2,2), (10,10), (15,16), (18,20), (3,3), (9,9), (4,4), (8,8), (5,5), (20,23), (7,7), (6,6), (14,15), (17,19), (13,14)]⟩,
  ⟨(9353/352), [(12,12), (1,1), (11,11), (18,20), (15,16), (2,2), (10,10), (20,23), (3,3), (9,9), (4,4), (8,8), (14,15), (5,5), (7,7), (6,6), (17,19), (13,14), (19,22), (21,25), (16,18)]⟩,
  ⟨(82573/3040), [(11,11), (15,16), (20,23), (1,1), (10,10), (2,2), (9,9), (14,15), (17,19), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (19,22), (13,14), (21,25), (16,18), (12,13), (18,21)]⟩,
  ⟨(48679/1760), [(10,10), (1,1), (17,19), (14,15), (9,9), (2,2), (8,8), (3,3), (19,22), (21,25), (7,7), (4,4), (6,6), (5,5), (13,14), (16,18), (12,13), (18,21), (20,24), (15,17), (11,12)]⟩,
  ⟨(85879/3040), [(9,9), (1,1), (8,8), (13,14), (2,2), (16,18), (7,7), (3,3), (6,6), (4,4), (5,5), (18,21), (12,13), (20,24), (15,17), (11,12), (17,20), (10,11), (14,16), (21,26), (19,23)]⟩,
  ⟨(9239/320), [(8,8), (18,21), (20,24), (1,1), (7,7), (2,2), (6,6), (12,13), (3,3), (5,5), (4,4), (15,17), (11,12), (17,20), (21,26), (19,23), (14,16), (10,11), (9,10), (16,19), (13,15)]⟩,
  ⟨(23573/800), [(7,7), (1,1), (12,13), (15,17), (6,6), (2,2), (5,5), (3,3), (4,4), (21,26), (17,20), (11,12), (19,23), (14,16), (10,11), (16,19), (9,10), (13,15), (20,25), (18,22), (8,9)]⟩,
  ⟨(9587/320), [(5,5), (1,1), (11,12), (4,4), (2,2), (3,3), (14,16), (10,11), (16,19), (20,25), (18,22), (13,15), (9,10), (8,9), (15,18), (21,27), (12,14), (7,8), (17,21), (19,24), (6,7)]⟩,
  ⟨(24443/800), [(5,5), (1,1), (4,4), (2,2), (3,3), (20,25), (16,19), (10,11), (18,22), (13,15), (9,10), (21,27), (15,18), (8,9), (12,14), (19,24), (17,21), (7,8), (6,7), (11,13), (14,17)]⟩,
  ⟨(29783/960), [(4,4), (1,1), (10,11), (3,3), (2,2), (13,15), (21,27), (9,10), (15,18), (19,24), (17,21), (12,14), (8,9), (7,8), (14,17), (11,13), (6,7), (20,26), (16,20), (18,23), (5,6)]⟩,
  ⟨(25313/800), [(3,3), (1,1), (2,2), (19,24), (15,18), (9,10), (17,21), (12,14), (8,9), (20,26), (14,17), (7,8), (11,13), (18,23), (16,20), (6,7), (5,6), (10,12), (21,28), (13,16), (4,5)]⟩
]
private theorem ramseyMidpoint19Paths4_checked :
    ramseyCellCheck 33 (87/160) (563/80) (25313/800) (⟨0, by decide⟩ : Fin 22) (60751/2400)
      ramseyMidpoint19Paths4 = true := by decide +kernel

private def ramseyMidpoint19Paths5 : List (RamseyCell 22) := [
  ⟨(30827/960), [(1,1), (12,14), (20,26), (8,9), (14,17), (18,23), (16,20), (11,13), (21,28), (7,8), (6,7), (13,16), (19,25), (10,12), (5,6), (15,19), (17,22), (4,5), (3,4), (9,11), (2,3)]⟩,
  ⟨(26183/800), [(1,1), (18,23), (14,17), (8,9), (16,20), (21,28), (11,13), (7,8), (19,25), (13,16), (6,7), (10,12), (17,22), (15,19), (5,6), (4,5), (9,11), (20,27), (12,15), (3,4), (2,3)]⟩,
  ⟨33, [(8,9), (11,13), (19,25), (7,8), (13,16), (17,22), (15,19), (10,12), (6,7), (20,27), (5,6), (12,15), (9,11), (4,5), (18,24), (3,4), (14,18), (16,21), (21,29), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint19Paths5_checked :
    ramseyCellCheck 33 (87/160) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (25313/800)
      ramseyMidpoint19Paths5 = true := by decide +kernel

private def ramseyMidpoint19Join0 := ramseyMidpoint19Paths0 ++ ramseyMidpoint19Paths1
private theorem ramseyMidpoint19Join0_checked :
    ramseyCellCheck 33 (87/160) (563/80) (22807/1760) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint19Join0 = true := ramseyCellCheck_append ramseyMidpoint19Paths0_checked ramseyMidpoint19Paths1_checked

private def ramseyMidpoint19Join1 := ramseyMidpoint19Paths2 ++ ramseyMidpoint19Paths3
private theorem ramseyMidpoint19Join1_checked :
    ramseyCellCheck 33 (87/160) (563/80) (60751/2400) (⟨0, by decide⟩ : Fin 22) (22807/1760)
      ramseyMidpoint19Join1 = true := ramseyCellCheck_append ramseyMidpoint19Paths2_checked ramseyMidpoint19Paths3_checked

private def ramseyMidpoint19Join2 := ramseyMidpoint19Paths4 ++ ramseyMidpoint19Paths5
private theorem ramseyMidpoint19Join2_checked :
    ramseyCellCheck 33 (87/160) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (60751/2400)
      ramseyMidpoint19Join2 = true := ramseyCellCheck_append ramseyMidpoint19Paths4_checked ramseyMidpoint19Paths5_checked

private def ramseyMidpoint19Join3 := ramseyMidpoint19Join0 ++ ramseyMidpoint19Join1
private theorem ramseyMidpoint19Join3_checked :
    ramseyCellCheck 33 (87/160) (563/80) (60751/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint19Join3 = true := ramseyCellCheck_append ramseyMidpoint19Join0_checked ramseyMidpoint19Join1_checked

private def ramseyMidpoint19Join4 := ramseyMidpoint19Join3 ++ ramseyMidpoint19Join2
private theorem ramseyMidpoint19Join4_checked :
    ramseyCellCheck 33 (87/160) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint19Join4 = true := ramseyCellCheck_append ramseyMidpoint19Join3_checked ramseyMidpoint19Join2_checked

private theorem ramseyMidpoint19 : ramseyMaxGap 33 22 (87/160) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint19Join4_checked
  have h := ramseyBound_of_numericCover 33 (87/160) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab19 :
    ∀ u ∈ Set.Icc ((107/200) : ℝ) (221/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (107/200) (221/400)
  convert ramseyMidpoint19 using 1 <;> norm_num

private def ramseyMidpoint20Paths0 : List (RamseyCell 22) := [
  ⟨(2991/6400), [(13,3), (20,7), (15,4), (7,1), (10,2), (6,1), (21,8), (18,6), (12,3), (5,1), (16,5), (9,2), (14,4), (4,1), (19,7), (3,1), (8,2), (11,3), (2,1), (1,1), (17,6)]⟩,
  ⟨(1647/1600), [(21,8), (7,1), (18,6), (10,2), (6,1), (16,5), (12,3), (14,4), (19,7), (9,2), (5,1), (4,1), (17,6), (11,3), (20,8), (8,2), (3,1), (15,5), (13,4), (2,1), (1,1)]⟩,
  ⟨(11431/7200), [(16,5), (12,3), (14,4), (19,7), (6,1), (9,2), (5,1), (17,6), (20,8), (11,3), (4,1), (8,2), (15,5), (13,4), (21,9), (3,1), (18,7), (2,1), (7,2), (10,3), (1,1)]⟩,
  ⟨(9547/4800), [(6,1), (20,8), (9,2), (17,6), (5,1), (11,3), (21,9), (15,5), (13,4), (8,2), (18,7), (4,1), (3,1), (10,3), (16,6), (7,2), (2,1), (19,8), (12,4), (14,5), (1,1)]⟩,
  ⟨(2089/800), [(9,2), (21,9), (15,5), (11,3), (13,4), (5,1), (18,7), (8,2), (4,1), (16,6), (19,8), (10,3), (3,1), (7,2), (14,5), (12,4), (2,1), (20,9), (17,7), (1,1), (6,2)]⟩,
  ⟨(47017/15200), [(11,3), (13,4), (5,1), (8,2), (19,8), (16,6), (4,1), (10,3), (14,5), (20,9), (12,4), (7,2), (3,1), (17,7), (21,10), (2,1), (9,3), (6,2), (1,1), (15,6), (18,8)]⟩,
  ⟨(2987/800), [(5,1), (8,2), (20,9), (14,5), (10,3), (12,4), (4,1), (21,10), (17,7), (7,2), (3,1), (15,6), (18,8), (9,3), (2,1), (6,2), (13,5), (11,4), (1,1), (19,9), (16,7)]⟩,
  ⟨(64079/15200), [(14,5), (17,7), (10,3), (12,4), (4,1), (7,2), (18,8), (15,6), (3,1), (9,3), (13,5), (19,9), (11,4), (6,2), (2,1), (16,7), (20,10), (1,1), (8,3), (5,2), (21,11)]⟩,
  ⟨(73417/15200), [(18,8), (15,6), (4,1), (7,2), (19,9), (13,5), (9,3), (11,4), (3,1), (20,10), (16,7), (6,2), (21,11), (2,1), (14,6), (17,8), (8,3), (1,1), (5,2), (12,5), (10,4)]⟩,
  ⟨(81141/15200), [(7,2), (20,10), (13,5), (4,1), (16,7), (9,3), (21,11), (11,4), (3,1), (17,8), (6,2), (14,6), (2,1), (8,3), (12,5), (18,9), (10,4), (5,2), (1,1), (15,7), (19,10)]⟩,
  ⟨(32983/5600), [(4,1), (11,4), (9,3), (17,8), (14,6), (3,1), (6,2), (18,9), (12,5), (8,3), (2,1), (10,4), (15,7), (19,10), (5,2), (1,1), (20,11), (13,6), (16,8), (21,12), (7,3)]⟩,
  ⟨(30559/4800), [(4,1), (14,6), (18,9), (6,2), (3,1), (12,5), (19,10), (15,7), (8,3), (10,4), (20,11), (2,1), (5,2), (21,12), (16,8), (13,6), (1,1), (7,3), (11,5), (9,4), (17,9)]⟩
]
private theorem ramseyMidpoint20Paths0_checked :
    ramseyCellCheck 33 (449/800) (563/80) (30559/4800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint20Paths0 = true := by decide +kernel

private def ramseyMidpoint20Paths1 : List (RamseyCell 22) := [
  ⟨(39269/5600), [(19,10), (12,5), (15,7), (20,11), (6,2), (3,1), (21,12), (10,4), (8,3), (16,8), (13,6), (2,1), (5,2), (17,9), (11,5), (7,3), (1,1), (9,4), (14,7), (18,10), (4,2)]⟩,
  ⟨(35947/4800), [(6,2), (10,4), (8,3), (16,8), (3,1), (13,6), (17,9), (5,2), (2,1), (11,5), (18,10), (14,7), (7,3), (9,4), (19,11), (1,1), (4,2), (20,12), (15,8), (21,13), (12,6)]⟩,
  ⟨(44927/5600), [(6,2), (8,3), (13,6), (3,1), (17,9), (18,10), (11,5), (5,2), (14,7), (2,1), (19,11), (9,4), (7,3), (20,12), (21,13), (15,8), (1,1), (12,6), (4,2), (16,9), (10,5)]⟩,
  ⟨(54623/6400), [(3,1), (19,11), (14,7), (11,5), (20,12), (21,13), (5,2), (9,4), (7,3), (15,8), (2,1), (12,6), (16,9), (4,2), (1,1), (10,5), (17,10), (13,7), (6,3), (8,4), (18,11)]⟩,
  ⟨(150821/16800), [(14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (7,3), (2,1), (12,6), (16,9), (17,10), (4,2), (10,5), (1,1), (13,7), (18,11), (6,3), (8,4), (19,12), (20,13), (21,14)]⟩,
  ⟨(23053/2400), [(3,1), (9,4), (16,9), (5,2), (12,6), (7,3), (17,10), (2,1), (18,11), (13,7), (10,5), (19,12), (20,13), (4,2), (21,14), (8,4), (1,1), (6,3), (14,8), (11,6), (15,9)]⟩,
  ⟨(152617/15200), [(12,6), (17,10), (5,2), (7,3), (18,11), (19,12), (13,7), (20,13), (21,14), (2,1), (10,5), (14,8), (4,2), (8,4), (6,3), (1,1), (11,6), (15,9), (16,10), (3,2), (9,5)]⟩,
  ⟨(335/32), [(7,3), (21,14), (20,13), (5,2), (13,7), (10,5), (2,1), (14,8), (8,4), (4,2), (6,3), (15,9), (11,6), (1,1), (16,10), (17,11), (9,5), (12,7), (3,2), (18,12), (19,13)]⟩,
  ⟨(26251/2400), [(10,5), (14,8), (15,9), (2,1), (8,4), (11,6), (4,2), (16,10), (6,3), (17,11), (18,12), (12,7), (21,15), (1,1), (19,13), (20,14), (9,5), (3,2), (7,4), (13,8), (5,3)]⟩,
  ⟨(9273/800), [(15,9), (16,10), (8,4), (11,6), (2,1), (17,11), (21,15), (18,12), (6,3), (20,14), (4,2), (19,13), (12,7), (9,5), (1,1), (13,8), (7,4), (3,2), (5,3), (14,9), (10,6)]⟩,
  ⟨(5789/480), [(8,4), (2,1), (12,7), (6,3), (4,2), (9,5), (13,8), (14,9), (1,1), (7,4), (10,6), (15,10), (3,2), (5,3), (16,11), (21,16), (17,12), (11,7), (20,15), (18,13), (19,14)]⟩,
  ⟨(71627/5600), [(12,7), (6,3), (2,1), (4,2), (9,5), (13,8), (14,9), (7,4), (10,6), (1,1), (15,10), (21,16), (16,11), (5,3), (3,2), (20,15), (17,12), (19,14), (18,13), (11,7), (8,5)]⟩
]
private theorem ramseyMidpoint20Paths1_checked :
    ramseyCellCheck 33 (449/800) (563/80) (71627/5600) (⟨0, by decide⟩ : Fin 22) (30559/4800)
      ramseyMidpoint20Paths1 = true := by decide +kernel

private def ramseyMidpoint20Paths2 : List (RamseyCell 22) := [
  ⟨(31639/2400), [(6,3), (9,5), (2,1), (14,9), (4,2), (21,16), (15,10), (20,15), (16,11), (10,6), (19,14), (17,12), (18,13), (7,4), (1,1), (5,3), (11,7), (3,2), (8,5), (12,8), (13,9)]⟩,
  ⟨(33397/2400), [(20,15), (15,10), (19,14), (4,2), (16,11), (2,1), (18,13), (17,12), (10,6), (7,4), (11,7), (5,3), (1,1), (3,2), (8,5), (12,8), (13,9), (21,17), (6,4), (14,10), (9,6)]⟩,
  ⟨(34333/2400), [(4,2), (10,6), (2,1), (7,4), (11,7), (12,8), (5,3), (8,5), (21,17), (1,1), (3,2), (13,9), (20,16), (14,10), (19,15), (15,11), (9,6), (18,14), (16,12), (17,13), (6,4)]⟩,
  ⟨(153157/10400), [(2,1), (7,4), (11,7), (12,8), (5,3), (21,17), (8,5), (13,9), (3,2), (1,1), (20,16), (14,10), (19,15), (15,11), (18,14), (16,12), (9,6), (17,13), (6,4), (10,7), (4,3)]⟩,
  ⟨(158727/10400), [(2,1), (12,8), (20,16), (13,9), (19,15), (8,5), (5,3), (14,10), (18,14), (15,11), (17,13), (16,12), (3,2), (1,1), (9,6), (6,4), (10,7), (4,3), (11,8), (21,18), (7,5)]⟩,
  ⟨(2519/160), [(2,1), (19,15), (13,9), (18,14), (14,10), (8,5), (17,13), (15,11), (16,12), (5,3), (9,6), (3,2), (1,1), (6,4), (10,7), (21,18), (11,8), (4,3), (7,5), (20,17), (12,9)]⟩,
  ⟨(117031/7200), [(8,5), (5,3), (9,6), (21,18), (3,2), (10,7), (1,1), (6,4), (20,17), (11,8), (19,16), (12,9), (7,5), (4,3), (18,15), (13,10), (17,14), (14,11), (16,13), (15,12), (2,2)]⟩,
  ⟨(13321/800), [(5,3), (21,18), (9,6), (20,17), (10,7), (3,2), (6,4), (19,16), (1,1), (11,8), (18,15), (12,9), (17,14), (13,10), (7,5), (16,13), (14,11), (15,12), (4,3), (2,2), (8,6)]⟩,
  ⟨(179557/10400), [(5,3), (20,17), (9,6), (19,16), (10,7), (3,2), (6,4), (18,15), (11,8), (17,14), (12,9), (1,1), (16,13), (13,10), (15,12), (14,11), (7,5), (4,3), (21,19), (8,6), (2,2)]⟩,
  ⟨(28327/1600), [(10,7), (17,14), (11,8), (16,13), (12,9), (6,4), (15,12), (3,2), (13,10), (14,11), (21,19), (1,1), (7,5), (4,3), (20,18), (8,6), (19,17), (2,2), (9,7), (5,4), (18,16)]⟩,
  ⟨(14391/800), [(11,8), (16,13), (12,9), (15,12), (13,10), (14,11), (6,4), (21,19), (3,2), (7,5), (20,18), (1,1), (4,3), (8,6), (19,17), (9,7), (18,16), (2,2), (5,4), (10,8), (17,15)]⟩,
  ⟨(26639/1440), [(6,4), (20,18), (3,2), (7,5), (19,17), (1,1), (8,6), (4,3), (18,16), (9,7), (17,15), (10,8), (5,4), (2,2), (16,14), (11,9), (15,13), (21,20), (12,10), (14,12), (13,11)]⟩
]
private theorem ramseyMidpoint20Paths2_checked :
    ramseyCellCheck 33 (449/800) (563/80) (26639/1440) (⟨0, by decide⟩ : Fin 22) (71627/5600)
      ramseyMidpoint20Paths2 = true := by decide +kernel

private def ramseyMidpoint20Paths3 : List (RamseyCell 22) := [
  ⟨(105897/5600), [(19,17), (3,2), (7,5), (18,16), (8,6), (1,1), (4,3), (17,15), (9,7), (16,14), (21,20), (10,8), (15,13), (11,9), (5,4), (14,12), (12,10), (13,11), (2,2), (20,19), (6,5)]⟩,
  ⟨(46651/2400), [(18,16), (3,2), (7,5), (17,15), (8,6), (21,20), (16,14), (1,1), (4,3), (9,7), (15,13), (10,8), (14,12), (11,9), (13,11), (12,10), (20,19), (5,4), (2,2), (19,18), (6,5)]⟩,
  ⟨(47533/2400), [(17,15), (7,5), (21,20), (3,2), (16,14), (8,6), (15,13), (9,7), (20,19), (4,3), (14,12), (10,8), (1,1), (13,11), (11,9), (12,10), (19,18), (5,4), (2,2), (18,17), (6,5)]⟩,
  ⟨(5159/256), [(3,2), (8,6), (15,13), (20,19), (9,7), (14,12), (10,8), (13,11), (11,9), (12,10), (4,3), (19,18), (1,1), (5,4), (18,17), (2,2), (6,5), (21,21), (17,16), (7,6), (16,15)]⟩,
  ⟨(182433/8800), [(9,7), (13,11), (19,18), (10,8), (12,10), (11,9), (4,3), (18,17), (1,1), (5,4), (21,21), (17,16), (6,5), (2,2), (16,15), (20,20), (7,6), (15,14), (8,7), (3,3), (14,13)]⟩,
  ⟨(136159/6400), [(18,17), (21,21), (4,3), (17,16), (1,1), (5,4), (20,20), (16,15), (6,5), (15,14), (2,2), (7,6), (14,13), (19,19), (8,7), (13,12), (9,8), (12,11), (10,9), (11,10), (3,3)]⟩,
  ⟨(156631/7200), [(17,16), (4,3), (20,20), (16,15), (5,4), (1,1), (15,14), (6,5), (19,19), (14,13), (7,6), (2,2), (13,12), (8,7), (12,11), (9,8), (11,10), (10,9), (18,18), (21,22), (3,3)]⟩,
  ⟨(24951/1120), [(4,3), (15,14), (19,19), (5,4), (1,1), (14,13), (6,5), (13,12), (7,6), (18,18), (21,22), (12,11), (8,7), (2,2), (11,10), (9,8), (10,9), (17,17), (3,3), (20,21), (16,16)]⟩,
  ⟨(36487/1600), [(4,3), (14,13), (5,4), (21,22), (18,18), (13,12), (1,1), (6,5), (12,11), (7,6), (11,10), (8,7), (10,9), (9,8), (17,17), (2,2), (20,21), (16,16), (3,3), (19,20), (15,15)]⟩,
  ⟨(129457/5600), [(18,18), (5,4), (13,12), (6,5), (12,11), (1,1), (17,17), (7,6), (11,10), (20,21), (8,7), (10,9), (9,8), (2,2), (16,16), (19,20), (3,3), (15,15), (21,23), (4,4), (14,14)]⟩,
  ⟨(320537/13600), [(5,4), (20,21), (12,11), (17,17), (6,5), (11,10), (7,6), (10,9), (8,7), (9,8), (1,1), (16,16), (19,20), (2,2), (15,15), (21,23), (3,3), (18,19), (14,14), (4,4), (13,13)]⟩,
  ⟨(363817/15200), [(11,10), (6,5), (10,9), (7,6), (9,8), (8,7), (16,16), (19,20), (1,1), (15,15), (21,23), (2,2), (18,19), (14,14), (3,3), (13,13), (4,4), (20,22), (17,18), (12,12), (5,5)]⟩
]
private theorem ramseyMidpoint20Paths3_checked :
    ramseyCellCheck 33 (449/800) (563/80) (363817/15200) (⟨0, by decide⟩ : Fin 22) (26639/1440)
      ramseyMidpoint20Paths3 = true := by decide +kernel

private def ramseyMidpoint20Paths4 : List (RamseyCell 22) := [
  ⟨(137327/5600), [(6,5), (9,8), (7,6), (8,7), (21,23), (15,15), (1,1), (18,19), (14,14), (2,2), (20,22), (13,13), (3,3), (17,18), (12,12), (4,4), (11,11), (5,5), (16,17), (19,21), (10,10)]⟩,
  ⟨(40079/1600), [(18,19), (14,14), (1,1), (20,22), (17,18), (13,13), (2,2), (12,12), (3,3), (19,21), (16,17), (11,11), (4,4), (21,24), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7), (15,16)]⟩,
  ⟨(162559/6400), [(14,14), (17,18), (1,1), (13,13), (19,21), (2,2), (12,12), (16,17), (21,24), (3,3), (11,11), (4,4), (10,10), (15,16), (5,5), (9,9), (18,20), (6,6), (8,8), (7,7), (20,23)]⟩,
  ⟨(351069/13600), [(13,13), (19,21), (21,24), (16,17), (1,1), (12,12), (2,2), (11,11), (18,20), (15,16), (3,3), (10,10), (4,4), (9,9), (20,23), (5,5), (8,8), (6,6), (7,7), (14,15), (17,19)]⟩,
  ⟨(231823/8800), [(12,12), (1,1), (11,11), (18,20), (15,16), (2,2), (20,23), (10,10), (3,3), (9,9), (4,4), (8,8), (14,15), (5,5), (7,7), (6,6), (17,19), (19,22), (13,14), (21,25), (16,18)]⟩,
  ⟨(863/32), [(11,11), (1,1), (10,10), (17,19), (14,15), (2,2), (9,9), (3,3), (8,8), (19,22), (21,25), (4,4), (7,7), (5,5), (6,6), (13,14), (16,18), (12,13), (18,21), (20,24), (15,17)]⟩,
  ⟨(241701/8800), [(10,10), (17,19), (14,15), (1,1), (21,25), (19,22), (9,9), (2,2), (8,8), (3,3), (7,7), (13,14), (4,4), (6,6), (5,5), (16,18), (18,21), (12,13), (20,24), (15,17), (11,12)]⟩,
  ⟨(22473/800), [(9,9), (1,1), (16,18), (8,8), (13,14), (2,2), (7,7), (3,3), (18,21), (6,6), (20,24), (4,4), (5,5), (12,13), (15,17), (11,12), (17,20), (21,26), (19,23), (14,16), (10,11)]⟩,
  ⟨(45467/1600), [(13,14), (8,8), (18,21), (20,24), (1,1), (7,7), (2,2), (6,6), (3,3), (5,5), (12,13), (4,4), (15,17), (11,12), (17,20), (21,26), (19,23), (14,16), (10,11), (9,10), (16,19)]⟩,
  ⟨(443017/15200), [(7,7), (12,13), (15,17), (1,1), (6,6), (21,26), (2,2), (5,5), (3,3), (4,4), (17,20), (19,23), (11,12), (14,16), (10,11), (16,19), (20,25), (9,10), (18,22), (13,15), (8,9)]⟩,
  ⟨(47263/1600), [(6,6), (1,1), (5,5), (2,2), (4,4), (11,12), (3,3), (14,16), (10,11), (16,19), (20,25), (18,22), (13,15), (9,10), (8,9), (15,18), (21,27), (12,14), (7,8), (17,21), (19,24)]⟩,
  ⟨(460079/15200), [(5,5), (20,25), (1,1), (4,4), (2,2), (3,3), (16,19), (18,22), (10,11), (13,15), (21,27), (9,10), (15,18), (19,24), (8,9), (17,21), (12,14), (7,8), (6,7), (11,13), (14,17)]⟩
]
private theorem ramseyMidpoint20Paths4_checked :
    ramseyCellCheck 33 (449/800) (563/80) (460079/15200) (⟨0, by decide⟩ : Fin 22) (363817/15200)
      ramseyMidpoint20Paths4 = true := by decide +kernel

private def ramseyMidpoint20Paths5 : List (RamseyCell 22) := [
  ⟨(49059/1600), [(4,4), (1,1), (3,3), (10,11), (2,2), (21,27), (13,15), (9,10), (19,24), (15,18), (17,21), (12,14), (8,9), (7,8), (20,26), (14,17), (11,13), (6,7), (18,23), (16,20), (5,6)]⟩,
  ⟨(274921/8800), [(3,3), (1,1), (2,2), (19,24), (15,18), (9,10), (17,21), (12,14), (8,9), (20,26), (14,17), (7,8), (11,13), (18,23), (16,20), (6,7), (5,6), (21,28), (10,12), (4,5), (13,16)]⟩,
  ⟨(151783/4800), [(2,2), (1,1), (9,10), (12,14), (20,26), (8,9), (14,17), (18,23), (16,20), (11,13), (21,28), (7,8), (6,7), (13,16), (19,25), (10,12), (5,6), (15,19), (17,22), (4,5), (3,4)]⟩,
  ⟨(51243/1600), [(2,2), (1,1), (12,14), (18,23), (14,17), (8,9), (16,20), (21,28), (11,13), (7,8), (19,25), (6,7), (13,16), (10,12), (17,22), (15,19), (5,6), (4,5), (3,4), (9,11), (20,27)]⟩,
  ⟨(78331/2400), [(1,1), (16,20), (8,9), (11,13), (19,25), (7,8), (13,16), (17,22), (15,19), (6,7), (10,12), (20,27), (5,6), (4,5), (12,15), (9,11), (18,24), (3,4), (2,3), (21,29), (14,18)]⟩,
  ⟨33, [(11,13), (17,22), (7,8), (13,16), (15,19), (20,27), (10,12), (6,7), (5,6), (18,24), (12,15), (21,29), (9,11), (4,5), (16,21), (14,18), (3,4), (2,3), (8,10), (1,2), (19,26)]⟩
]
private theorem ramseyMidpoint20Paths5_checked :
    ramseyCellCheck 33 (449/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (460079/15200)
      ramseyMidpoint20Paths5 = true := by decide +kernel

private def ramseyMidpoint20Join0 := ramseyMidpoint20Paths0 ++ ramseyMidpoint20Paths1
private theorem ramseyMidpoint20Join0_checked :
    ramseyCellCheck 33 (449/800) (563/80) (71627/5600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint20Join0 = true := ramseyCellCheck_append ramseyMidpoint20Paths0_checked ramseyMidpoint20Paths1_checked

private def ramseyMidpoint20Join1 := ramseyMidpoint20Paths2 ++ ramseyMidpoint20Paths3
private theorem ramseyMidpoint20Join1_checked :
    ramseyCellCheck 33 (449/800) (563/80) (363817/15200) (⟨0, by decide⟩ : Fin 22) (71627/5600)
      ramseyMidpoint20Join1 = true := ramseyCellCheck_append ramseyMidpoint20Paths2_checked ramseyMidpoint20Paths3_checked

private def ramseyMidpoint20Join2 := ramseyMidpoint20Paths4 ++ ramseyMidpoint20Paths5
private theorem ramseyMidpoint20Join2_checked :
    ramseyCellCheck 33 (449/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (363817/15200)
      ramseyMidpoint20Join2 = true := ramseyCellCheck_append ramseyMidpoint20Paths4_checked ramseyMidpoint20Paths5_checked

private def ramseyMidpoint20Join3 := ramseyMidpoint20Join0 ++ ramseyMidpoint20Join1
private theorem ramseyMidpoint20Join3_checked :
    ramseyCellCheck 33 (449/800) (563/80) (363817/15200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint20Join3 = true := ramseyCellCheck_append ramseyMidpoint20Join0_checked ramseyMidpoint20Join1_checked

private def ramseyMidpoint20Join4 := ramseyMidpoint20Join3 ++ ramseyMidpoint20Join2
private theorem ramseyMidpoint20Join4_checked :
    ramseyCellCheck 33 (449/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint20Join4 = true := ramseyCellCheck_append ramseyMidpoint20Join3_checked ramseyMidpoint20Join2_checked

private theorem ramseyMidpoint20 : ramseyMaxGap 33 22 (449/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint20Join4_checked
  have h := ramseyBound_of_numericCover 33 (449/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab20 :
    ∀ u ∈ Set.Icc ((221/400) : ℝ) (57/100), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (221/400) (57/100)
  convert ramseyMidpoint20 using 1 <;> norm_num

private def ramseyMidpoint21Paths0 : List (RamseyCell 22) := [
  ⟨(2143/4800), [(7,1), (21,8), (10,2), (18,6), (6,1), (12,3), (16,5), (14,4), (9,2), (19,7), (5,1), (4,1), (11,3), (17,6), (8,2), (3,1), (20,8), (2,1), (13,4), (15,5), (1,1)]⟩,
  ⟨(14499/15200), [(7,1), (10,2), (16,5), (12,3), (6,1), (14,4), (19,7), (9,2), (5,1), (17,6), (20,8), (4,1), (11,3), (8,2), (15,5), (3,1), (13,4), (21,9), (2,1), (1,1), (18,7)]⟩,
  ⟨(3637/2400), [(16,5), (19,7), (12,3), (14,4), (6,1), (9,2), (20,8), (17,6), (5,1), (11,3), (15,5), (4,1), (21,9), (13,4), (8,2), (18,7), (3,1), (2,1), (7,2), (10,3), (1,1)]⟩,
  ⟨(3163/1600), [(6,1), (17,6), (9,2), (21,9), (15,5), (5,1), (11,3), (13,4), (18,7), (8,2), (4,1), (3,1), (16,6), (19,8), (10,3), (7,2), (2,1), (14,5), (12,4), (1,1), (20,9)]⟩,
  ⟨(3951/1600), [(9,2), (15,5), (18,7), (11,3), (13,4), (5,1), (8,2), (19,8), (4,1), (16,6), (10,3), (3,1), (14,5), (7,2), (20,9), (12,4), (2,1), (17,7), (21,10), (1,1), (6,2)]⟩,
  ⟨(21607/7200), [(11,3), (19,8), (5,1), (16,6), (8,2), (20,9), (4,1), (14,5), (10,3), (12,4), (17,7), (7,2), (21,10), (3,1), (2,1), (15,6), (9,3), (18,8), (6,2), (1,1), (13,5)]⟩,
  ⟨(5803/1600), [(5,1), (8,2), (14,5), (21,10), (17,7), (10,3), (12,4), (4,1), (7,2), (18,8), (3,1), (15,6), (9,3), (2,1), (13,5), (6,2), (19,9), (11,4), (1,1), (16,7), (20,10)]⟩,
  ⟨(58493/15200), [(8,2), (21,10), (5,1), (14,5), (17,7), (10,3), (12,4), (4,1), (7,2), (18,8), (15,6), (3,1), (9,3), (19,9), (13,5), (11,4), (2,1), (6,2), (16,7), (20,10), (1,1)]⟩,
  ⟨(4839/1120), [(10,3), (18,8), (15,6), (4,1), (7,2), (19,9), (13,5), (9,3), (3,1), (11,4), (20,10), (16,7), (6,2), (2,1), (21,11), (14,6), (17,8), (1,1), (8,3), (5,2), (12,5)]⟩,
  ⟨(22987/4800), [(19,9), (7,2), (4,1), (20,10), (13,5), (16,7), (9,3), (21,11), (11,4), (3,1), (6,2), (17,8), (14,6), (2,1), (8,3), (12,5), (18,9), (10,4), (1,1), (5,2), (15,7)]⟩,
  ⟨(76087/15200), [(7,2), (4,1), (20,10), (13,5), (16,7), (9,3), (21,11), (11,4), (3,1), (6,2), (17,8), (14,6), (2,1), (8,3), (12,5), (18,9), (10,4), (1,1), (5,2), (15,7), (19,10)]⟩,
  ⟨(4503/800), [(16,7), (7,2), (4,1), (11,4), (9,3), (17,8), (14,6), (3,1), (6,2), (18,9), (12,5), (2,1), (8,3), (10,4), (19,10), (15,7), (5,2), (1,1), (20,11), (21,12), (13,6)]⟩
]
private theorem ramseyMidpoint21Paths0_checked :
    ramseyCellCheck 33 (463/800) (563/80) (4503/800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint21Paths0 = true := by decide +kernel

private def ramseyMidpoint21Paths1 : List (RamseyCell 22) := [
  ⟨(93699/15200), [(4,1), (14,6), (18,9), (19,10), (6,2), (3,1), (12,5), (15,7), (20,11), (8,3), (10,4), (21,12), (2,1), (5,2), (16,8), (13,6), (1,1), (7,3), (17,9), (11,5), (9,4)]⟩,
  ⟨(48007/7200), [(19,10), (20,11), (12,5), (15,7), (6,2), (21,12), (3,1), (10,4), (8,3), (16,8), (13,6), (2,1), (5,2), (17,9), (11,5), (1,1), (7,3), (9,4), (18,10), (14,7), (4,2)]⟩,
  ⟨(34099/4800), [(6,2), (10,4), (16,8), (8,3), (3,1), (13,6), (17,9), (5,2), (2,1), (18,10), (11,5), (14,7), (7,3), (19,11), (9,4), (1,1), (20,12), (21,13), (4,2), (15,8), (12,6)]⟩,
  ⟨(49151/6400), [(10,4), (6,2), (8,3), (13,6), (3,1), (17,9), (18,10), (11,5), (5,2), (14,7), (2,1), (19,11), (20,12), (9,4), (7,3), (21,13), (15,8), (1,1), (12,6), (4,2), (16,9)]⟩,
  ⟨(19753/2400), [(18,10), (19,11), (3,1), (20,12), (14,7), (21,13), (11,5), (5,2), (9,4), (2,1), (15,8), (7,3), (12,6), (16,9), (1,1), (4,2), (10,5), (17,10), (13,7), (6,3), (8,4)]⟩,
  ⟨(144647/16800), [(14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (7,3), (2,1), (12,6), (16,9), (17,10), (4,2), (1,1), (10,5), (13,7), (18,11), (6,3), (8,4), (19,12), (20,13), (21,14)]⟩,
  ⟨(14511/1600), [(3,1), (15,8), (9,4), (5,2), (16,9), (7,3), (12,6), (2,1), (17,10), (18,11), (13,7), (10,5), (19,12), (4,2), (20,13), (21,14), (1,1), (8,4), (6,3), (14,8), (11,6)]⟩,
  ⟨(22969/2400), [(9,4), (12,6), (17,10), (5,2), (7,3), (18,11), (19,12), (21,14), (20,13), (2,1), (13,7), (10,5), (4,2), (14,8), (8,4), (6,3), (1,1), (11,6), (15,9), (16,10), (3,2)]⟩,
  ⟨(16363/1600), [(7,3), (5,2), (13,7), (10,5), (2,1), (14,8), (8,4), (4,2), (15,9), (6,3), (11,6), (1,1), (16,10), (17,11), (12,7), (9,5), (18,12), (21,15), (3,2), (19,13), (20,14)]⟩,
  ⟨(25747/2400), [(10,5), (14,8), (15,9), (2,1), (8,4), (11,6), (16,10), (4,2), (6,3), (17,11), (21,15), (18,12), (20,14), (19,13), (1,1), (12,7), (9,5), (3,2), (13,8), (7,4), (5,3)]⟩,
  ⟨(9133/800), [(15,9), (16,10), (8,4), (11,6), (2,1), (17,11), (21,15), (18,12), (20,14), (19,13), (6,3), (4,2), (12,7), (9,5), (1,1), (13,8), (7,4), (3,2), (5,3), (14,9), (10,6)]⟩,
  ⟨(25309/2080), [(8,4), (12,7), (2,1), (6,3), (4,2), (9,5), (13,8), (14,9), (1,1), (7,4), (10,6), (15,10), (3,2), (5,3), (21,16), (16,11), (20,15), (17,12), (19,14), (18,13), (11,7)]⟩
]
private theorem ramseyMidpoint21Paths1_checked :
    ramseyCellCheck 33 (463/800) (563/80) (25309/2080) (⟨0, by decide⟩ : Fin 22) (4503/800)
      ramseyMidpoint21Paths1 = true := by decide +kernel

private def ramseyMidpoint21Paths2 : List (RamseyCell 22) := [
  ⟨(61879/4800), [(6,3), (13,8), (9,5), (2,1), (4,2), (14,9), (21,16), (15,10), (20,15), (16,11), (10,6), (19,14), (17,12), (18,13), (7,4), (1,1), (5,3), (11,7), (3,2), (8,5), (12,8)]⟩,
  ⟨(15399/1120), [(15,10), (19,14), (16,11), (18,13), (17,12), (4,2), (2,1), (10,6), (7,4), (11,7), (5,3), (1,1), (3,2), (12,8), (8,5), (13,9), (21,17), (14,10), (6,4), (20,16), (9,6)]⟩,
  ⟨(34081/2400), [(4,2), (10,6), (2,1), (7,4), (11,7), (12,8), (21,17), (5,3), (8,5), (1,1), (3,2), (13,9), (20,16), (14,10), (19,15), (15,11), (18,14), (16,12), (17,13), (9,6), (6,4)]⟩,
  ⟨(83477/5600), [(11,7), (2,1), (21,17), (7,4), (12,8), (20,16), (13,9), (19,15), (8,5), (5,3), (14,10), (18,14), (15,11), (17,13), (16,12), (3,2), (1,1), (9,6), (6,4), (10,7), (4,3)]⟩,
  ⟨(12147/800), [(2,1), (12,8), (19,15), (13,9), (18,14), (14,10), (17,13), (15,11), (16,12), (8,5), (5,3), (3,2), (9,6), (1,1), (6,4), (10,7), (21,18), (11,8), (20,17), (4,3), (7,5)]⟩,
  ⟨(114007/7200), [(15,11), (8,5), (5,3), (9,6), (21,18), (3,2), (1,1), (10,7), (6,4), (20,17), (11,8), (19,16), (12,9), (4,3), (7,5), (18,15), (13,10), (17,14), (14,11), (2,2), (16,13)]⟩,
  ⟨(13073/800), [(5,3), (9,6), (20,17), (10,7), (19,16), (3,2), (6,4), (1,1), (11,8), (18,15), (12,9), (17,14), (13,10), (16,13), (14,11), (15,12), (7,5), (4,3), (2,2), (8,6), (21,19)]⟩,
  ⟨(122341/7200), [(9,6), (5,3), (19,16), (10,7), (18,15), (11,8), (3,2), (6,4), (17,14), (12,9), (16,13), (13,10), (1,1), (15,12), (14,11), (7,5), (21,19), (4,3), (8,6), (20,18), (2,2)]⟩,
  ⟨(111919/6400), [(10,7), (17,14), (11,8), (16,13), (12,9), (15,12), (6,4), (13,10), (14,11), (21,19), (3,2), (1,1), (7,5), (20,18), (4,3), (8,6), (19,17), (9,7), (2,2), (18,16), (5,4)]⟩,
  ⟨(5227/288), [(13,10), (6,4), (20,18), (3,2), (7,5), (19,17), (1,1), (8,6), (4,3), (18,16), (9,7), (17,15), (10,8), (2,2), (5,4), (16,14), (21,20), (11,9), (15,13), (12,10), (14,12)]⟩,
  ⟨(119327/6400), [(6,4), (19,17), (3,2), (7,5), (18,16), (8,6), (1,1), (17,15), (4,3), (21,20), (9,7), (16,14), (10,8), (15,13), (11,9), (14,12), (5,4), (12,10), (13,11), (20,19), (2,2)]⟩,
  ⟨(200679/10400), [(7,5), (3,2), (17,15), (21,20), (8,6), (16,14), (9,7), (1,1), (4,3), (15,13), (20,19), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2), (6,5), (18,17)]⟩
]
private theorem ramseyMidpoint21Paths2_checked :
    ramseyCellCheck 33 (463/800) (563/80) (200679/10400) (⟨0, by decide⟩ : Fin 22) (25309/2080)
      ramseyMidpoint21Paths2 = true := by decide +kernel

private def ramseyMidpoint21Paths3 : List (RamseyCell 22) := [
  ⟨(109831/5600), [(17,15), (21,20), (7,5), (3,2), (16,14), (8,6), (15,13), (20,19), (9,7), (4,3), (1,1), (14,12), (10,8), (13,11), (11,9), (12,10), (19,18), (5,4), (2,2), (18,17), (6,5)]⟩,
  ⟨(25347/1280), [(3,2), (20,19), (8,6), (15,13), (9,7), (14,12), (10,8), (13,11), (11,9), (12,10), (4,3), (19,18), (1,1), (5,4), (18,17), (2,2), (21,21), (6,5), (17,16), (7,6), (16,15)]⟩,
  ⟨(9731/480), [(3,2), (8,6), (14,12), (9,7), (19,18), (13,11), (10,8), (12,10), (11,9), (4,3), (1,1), (18,17), (21,21), (5,4), (17,16), (2,2), (6,5), (16,15), (20,20), (7,6), (15,14)]⟩,
  ⟨(100099/4800), [(12,10), (10,8), (11,9), (18,17), (21,21), (4,3), (1,1), (17,16), (5,4), (20,20), (16,15), (6,5), (2,2), (15,14), (7,6), (14,13), (19,19), (8,7), (13,12), (3,3), (9,8)]⟩,
  ⟨(51433/2400), [(17,16), (20,20), (4,3), (16,15), (1,1), (5,4), (15,14), (19,19), (6,5), (14,13), (2,2), (7,6), (13,12), (8,7), (18,18), (12,11), (21,22), (9,8), (11,10), (10,9), (3,3)]⟩,
  ⟨(21131/960), [(16,15), (4,3), (19,19), (15,14), (5,4), (1,1), (14,13), (6,5), (21,22), (13,12), (18,18), (7,6), (12,11), (2,2), (8,7), (11,10), (9,8), (10,9), (17,17), (20,21), (3,3)]⟩,
  ⟨(35479/1600), [(15,14), (4,3), (14,13), (5,4), (21,22), (18,18), (1,1), (13,12), (6,5), (12,11), (7,6), (11,10), (8,7), (10,9), (9,8), (17,17), (2,2), (20,21), (16,16), (3,3), (19,20)]⟩,
  ⟨(236793/10400), [(14,13), (18,18), (5,4), (13,12), (6,5), (1,1), (12,11), (17,17), (7,6), (20,21), (11,10), (8,7), (10,9), (9,8), (2,2), (16,16), (19,20), (3,3), (15,15), (21,23), (4,4)]⟩,
  ⟨(315539/13600), [(20,21), (17,17), (5,4), (12,11), (6,5), (11,10), (7,6), (10,9), (1,1), (8,7), (9,8), (16,16), (19,20), (2,2), (15,15), (21,23), (18,19), (3,3), (14,14), (4,4), (13,13)]⟩,
  ⟨(320623/13600), [(12,11), (5,4), (11,10), (6,5), (10,9), (7,6), (9,8), (8,7), (16,16), (1,1), (19,20), (21,23), (15,15), (2,2), (18,19), (14,14), (3,3), (13,13), (4,4), (20,22), (17,18)]⟩,
  ⟨(135759/5600), [(10,9), (6,5), (9,8), (7,6), (21,23), (8,7), (15,15), (1,1), (18,19), (14,14), (2,2), (20,22), (13,13), (17,18), (3,3), (12,12), (4,4), (11,11), (19,21), (16,17), (5,5)]⟩,
  ⟨(158927/6400), [(18,19), (20,22), (14,14), (1,1), (17,18), (13,13), (2,2), (12,12), (19,21), (3,3), (16,17), (21,24), (11,11), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (15,16), (7,7)]⟩
]
private theorem ramseyMidpoint21Paths3_checked :
    ramseyCellCheck 33 (463/800) (563/80) (158927/6400) (⟨0, by decide⟩ : Fin 22) (200679/10400)
      ramseyMidpoint21Paths3 = true := by decide +kernel

private def ramseyMidpoint21Paths4 : List (RamseyCell 22) := [
  ⟨(142241/5600), [(17,18), (13,13), (1,1), (19,21), (21,24), (12,12), (16,17), (2,2), (11,11), (3,3), (10,10), (4,4), (18,20), (15,16), (9,9), (5,5), (8,8), (6,6), (7,7), (20,23), (14,15)]⟩,
  ⟨(270583/10400), [(21,24), (16,17), (12,12), (1,1), (11,11), (2,2), (18,20), (15,16), (20,23), (10,10), (3,3), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (14,15), (17,19), (19,22), (13,14)]⟩,
  ⟨(127879/4800), [(18,20), (20,23), (15,16), (11,11), (1,1), (10,10), (2,2), (17,19), (9,9), (14,15), (3,3), (8,8), (4,4), (19,22), (7,7), (21,25), (5,5), (6,6), (13,14), (16,18), (12,13)]⟩,
  ⟨(240007/8800), [(10,10), (1,1), (17,19), (14,15), (21,25), (19,22), (9,9), (2,2), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (13,14), (16,18), (18,21), (12,13), (20,24), (15,17), (11,12)]⟩,
  ⟨(22333/800), [(9,9), (16,18), (1,1), (13,14), (8,8), (20,24), (2,2), (18,21), (7,7), (3,3), (6,6), (4,4), (5,5), (12,13), (15,17), (11,12), (21,26), (17,20), (19,23), (14,16), (10,11)]⟩,
  ⟨(4569/160), [(13,14), (20,24), (18,21), (8,8), (1,1), (7,7), (2,2), (6,6), (12,13), (3,3), (5,5), (15,17), (4,4), (21,26), (17,20), (19,23), (11,12), (14,16), (10,11), (16,19), (9,10)]⟩,
  ⟨(46591/1600), [(7,7), (19,23), (17,20), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (14,16), (10,11), (20,25), (16,19), (18,22), (13,15), (9,10), (8,9), (21,27), (15,18), (12,14)]⟩,
  ⟨(5755/192), [(11,12), (20,25), (5,5), (1,1), (4,4), (2,2), (3,3), (16,19), (18,22), (10,11), (13,15), (21,27), (9,10), (15,18), (19,24), (17,21), (8,9), (12,14), (7,8), (6,7), (14,17)]⟩,
  ⟨(514247/16800), [(4,4), (1,1), (10,11), (3,3), (2,2), (13,15), (19,24), (15,18), (9,10), (17,21), (12,14), (8,9), (20,26), (14,17), (7,8), (11,13), (18,23), (16,20), (6,7), (5,6), (21,28)]⟩,
  ⟨(149431/4800), [(3,3), (1,1), (2,2), (9,10), (12,14), (20,26), (8,9), (14,17), (18,23), (16,20), (11,13), (21,28), (7,8), (6,7), (13,16), (19,25), (10,12), (5,6), (4,5), (15,19), (17,22)]⟩,
  ⟨(431797/13600), [(2,2), (1,1), (12,14), (18,23), (14,17), (21,28), (8,9), (16,20), (11,13), (7,8), (19,25), (13,16), (6,7), (10,12), (17,22), (15,19), (5,6), (4,5), (20,27), (3,4), (9,11)]⟩,
  ⟨(154987/4800), [(1,1), (8,9), (11,13), (19,25), (7,8), (13,16), (17,22), (15,19), (10,12), (20,27), (6,7), (5,6), (12,15), (18,24), (9,11), (21,29), (4,5), (3,4), (14,18), (16,21), (2,3)]⟩
]
private theorem ramseyMidpoint21Paths4_checked :
    ramseyCellCheck 33 (463/800) (563/80) (154987/4800) (⟨0, by decide⟩ : Fin 22) (158927/6400)
      ramseyMidpoint21Paths4 = true := by decide +kernel

private def ramseyMidpoint21Paths5 : List (RamseyCell 22) := [
  ⟨(288649/8800), [(1,1), (8,9), (19,25), (11,13), (17,22), (7,8), (13,16), (15,19), (20,27), (10,12), (6,7), (5,6), (18,24), (21,29), (12,15), (9,11), (4,5), (16,21), (14,18), (3,4), (2,3)]⟩,
  ⟨33, [(17,22), (13,16), (20,27), (15,19), (7,8), (10,12), (6,7), (21,29), (18,24), (12,15), (5,6), (9,11), (16,21), (14,18), (4,5), (19,26), (3,4), (2,3), (8,10), (1,2), (11,14)]⟩
]
private theorem ramseyMidpoint21Paths5_checked :
    ramseyCellCheck 33 (463/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (154987/4800)
      ramseyMidpoint21Paths5 = true := by decide +kernel

private def ramseyMidpoint21Join0 := ramseyMidpoint21Paths0 ++ ramseyMidpoint21Paths1
private theorem ramseyMidpoint21Join0_checked :
    ramseyCellCheck 33 (463/800) (563/80) (25309/2080) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint21Join0 = true := ramseyCellCheck_append ramseyMidpoint21Paths0_checked ramseyMidpoint21Paths1_checked

private def ramseyMidpoint21Join1 := ramseyMidpoint21Paths2 ++ ramseyMidpoint21Paths3
private theorem ramseyMidpoint21Join1_checked :
    ramseyCellCheck 33 (463/800) (563/80) (158927/6400) (⟨0, by decide⟩ : Fin 22) (25309/2080)
      ramseyMidpoint21Join1 = true := ramseyCellCheck_append ramseyMidpoint21Paths2_checked ramseyMidpoint21Paths3_checked

private def ramseyMidpoint21Join2 := ramseyMidpoint21Paths4 ++ ramseyMidpoint21Paths5
private theorem ramseyMidpoint21Join2_checked :
    ramseyCellCheck 33 (463/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (158927/6400)
      ramseyMidpoint21Join2 = true := ramseyCellCheck_append ramseyMidpoint21Paths4_checked ramseyMidpoint21Paths5_checked

private def ramseyMidpoint21Join3 := ramseyMidpoint21Join0 ++ ramseyMidpoint21Join1
private theorem ramseyMidpoint21Join3_checked :
    ramseyCellCheck 33 (463/800) (563/80) (158927/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint21Join3 = true := ramseyCellCheck_append ramseyMidpoint21Join0_checked ramseyMidpoint21Join1_checked

private def ramseyMidpoint21Join4 := ramseyMidpoint21Join3 ++ ramseyMidpoint21Join2
private theorem ramseyMidpoint21Join4_checked :
    ramseyCellCheck 33 (463/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint21Join4 = true := ramseyCellCheck_append ramseyMidpoint21Join3_checked ramseyMidpoint21Join2_checked

private theorem ramseyMidpoint21 : ramseyMaxGap 33 22 (463/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint21Join4_checked
  have h := ramseyBound_of_numericCover 33 (463/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab21 :
    ∀ u ∈ Set.Icc ((57/100) : ℝ) (47/80), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (57/100) (47/80)
  convert ramseyMidpoint21 using 1 <;> norm_num

private def ramseyMidpoint22Paths0 : List (RamseyCell 22) := [
  ⟨(71/128), [(7,1), (18,6), (10,2), (16,5), (6,1), (12,3), (14,4), (19,7), (9,2), (5,1), (4,1), (20,8), (17,6), (11,3), (8,2), (3,1), (15,5), (13,4), (2,1), (21,9), (1,1)]⟩,
  ⟨(407/320), [(16,5), (19,7), (12,3), (14,4), (6,1), (9,2), (20,8), (17,6), (5,1), (11,3), (21,9), (15,5), (4,1), (13,4), (8,2), (18,7), (3,1), (2,1), (7,2), (1,1), (10,3)]⟩,
  ⟨(5563/3200), [(6,1), (17,6), (9,2), (21,9), (15,5), (5,1), (11,3), (13,4), (18,7), (8,2), (4,1), (3,1), (19,8), (16,6), (10,3), (7,2), (2,1), (14,5), (12,4), (1,1), (20,9)]⟩,
  ⟨(73391/30400), [(15,5), (18,7), (11,3), (13,4), (5,1), (8,2), (19,8), (16,6), (4,1), (10,3), (20,9), (14,5), (3,1), (12,4), (7,2), (17,7), (21,10), (2,1), (1,1), (6,2), (9,3)]⟩,
  ⟨(195/64), [(19,8), (16,6), (5,1), (8,2), (20,9), (14,5), (4,1), (10,3), (21,10), (12,4), (17,7), (7,2), (3,1), (2,1), (18,8), (15,6), (9,3), (6,2), (1,1), (13,5), (11,4)]⟩,
  ⟨(109377/30400), [(21,10), (5,1), (8,2), (14,5), (17,7), (10,3), (12,4), (4,1), (7,2), (18,8), (15,6), (3,1), (9,3), (19,9), (13,5), (2,1), (11,4), (6,2), (16,7), (20,10), (1,1)]⟩,
  ⟨(126191/30400), [(12,4), (10,3), (18,8), (15,6), (4,1), (7,2), (19,9), (13,5), (3,1), (9,3), (20,10), (11,4), (16,7), (6,2), (21,11), (2,1), (1,1), (17,8), (14,6), (8,3), (5,2)]⟩,
  ⟨(7717/1600), [(19,9), (20,10), (4,1), (7,2), (13,5), (16,7), (21,11), (9,3), (11,4), (3,1), (6,2), (17,8), (14,6), (2,1), (8,3), (18,9), (12,5), (1,1), (10,4), (5,2), (15,7)]⟩,
  ⟨(8807/1600), [(7,2), (4,1), (11,4), (9,3), (17,8), (14,6), (3,1), (18,9), (6,2), (12,5), (19,10), (8,3), (2,1), (15,7), (10,4), (20,11), (5,2), (1,1), (21,12), (16,8), (13,6)]⟩,
  ⟨(19489/3200), [(4,1), (18,9), (14,6), (19,10), (20,11), (6,2), (12,5), (3,1), (15,7), (21,12), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3), (11,5), (9,4)]⟩,
  ⟨(10701/1600), [(20,11), (21,12), (15,7), (12,5), (6,2), (3,1), (10,4), (8,3), (16,8), (13,6), (2,1), (17,9), (5,2), (11,5), (18,10), (7,3), (1,1), (14,7), (9,4), (19,11), (4,2)]⟩,
  ⟨(23277/3200), [(16,8), (6,2), (10,4), (8,3), (3,1), (17,9), (13,6), (18,10), (19,11), (5,2), (11,5), (2,1), (14,7), (20,12), (21,13), (7,3), (9,4), (1,1), (15,8), (4,2), (12,6)]⟩
]
private theorem ramseyMidpoint22Paths0_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (23277/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint22Paths0 = true := by decide +kernel

private def ramseyMidpoint22Paths1 : List (RamseyCell 22) := [
  ⟨(2519/320), [(8,3), (18,10), (3,1), (19,11), (20,12), (14,7), (21,13), (11,5), (5,2), (2,1), (9,4), (7,3), (15,8), (12,6), (1,1), (16,9), (4,2), (10,5), (17,10), (6,3), (13,7)]⟩,
  ⟨(93601/11200), [(14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (7,3), (2,1), (12,6), (16,9), (17,10), (1,1), (4,2), (10,5), (13,7), (18,11), (6,3), (8,4), (19,12), (20,13), (21,14)]⟩,
  ⟨(14489/1600), [(3,1), (9,4), (16,9), (5,2), (12,6), (7,3), (17,10), (2,1), (18,11), (19,12), (13,7), (20,13), (21,14), (10,5), (4,2), (1,1), (8,4), (6,3), (14,8), (11,6), (15,9)]⟩,
  ⟨(6903/704), [(12,6), (18,11), (21,14), (19,12), (5,2), (7,3), (20,13), (13,7), (2,1), (10,5), (14,8), (4,2), (8,4), (6,3), (1,1), (15,9), (11,6), (16,10), (17,11), (3,2), (9,5)]⟩,
  ⟨(33301/3200), [(5,2), (10,5), (14,8), (2,1), (15,9), (8,4), (11,6), (4,2), (6,3), (16,10), (17,11), (1,1), (21,15), (18,12), (20,14), (19,13), (12,7), (9,5), (3,2), (7,4), (13,8)]⟩,
  ⟨(193409/17600), [(10,5), (15,9), (16,10), (2,1), (8,4), (11,6), (21,15), (17,11), (20,14), (18,12), (4,2), (6,3), (19,13), (12,7), (1,1), (9,5), (13,8), (3,2), (7,4), (5,3), (14,9)]⟩,
  ⟨(3787/320), [(8,4), (2,1), (12,7), (6,3), (4,2), (9,5), (13,8), (14,9), (1,1), (7,4), (10,6), (15,10), (21,16), (3,2), (5,3), (16,11), (20,15), (17,12), (19,14), (18,13), (11,7)]⟩,
  ⟨(40877/3200), [(6,3), (13,8), (2,1), (9,5), (4,2), (14,9), (21,16), (15,10), (20,15), (16,11), (19,14), (10,6), (17,12), (18,13), (7,4), (1,1), (5,3), (3,2), (11,7), (8,5), (12,8)]⟩,
  ⟨(371947/27200), [(4,2), (2,1), (10,6), (7,4), (11,7), (5,3), (1,1), (12,8), (3,2), (8,5), (21,17), (13,9), (20,16), (14,10), (19,15), (9,6), (6,4), (15,11), (18,14), (16,12), (17,13)]⟩,
  ⟨(68657/4800), [(4,2), (2,1), (7,4), (11,7), (21,17), (12,8), (20,16), (5,3), (8,5), (13,9), (19,15), (14,10), (1,1), (3,2), (18,14), (15,11), (17,13), (16,12), (9,6), (6,4), (10,7)]⟩,
  ⟨(80311/5440), [(7,4), (2,1), (12,8), (19,15), (13,9), (18,14), (14,10), (17,13), (8,5), (15,11), (16,12), (5,3), (3,2), (1,1), (9,6), (6,4), (10,7), (21,18), (4,3), (11,8), (20,17)]⟩,
  ⟨(74339/4800), [(2,1), (17,13), (14,10), (16,12), (15,11), (8,5), (5,3), (9,6), (21,18), (3,2), (1,1), (6,4), (10,7), (20,17), (11,8), (19,16), (4,3), (7,5), (12,9), (18,15), (13,10)]⟩
]
private theorem ramseyMidpoint22Paths1_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (74339/4800) (⟨0, by decide⟩ : Fin 22) (23277/3200)
      ramseyMidpoint22Paths1 = true := by decide +kernel

private def ramseyMidpoint22Paths2 : List (RamseyCell 22) := [
  ⟨(433753/27200), [(8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (10,7), (19,16), (6,4), (1,1), (11,8), (18,15), (12,9), (17,14), (13,10), (16,13), (7,5), (14,11), (15,12), (4,3), (2,2)]⟩,
  ⟨(80021/4800), [(5,3), (9,6), (19,16), (10,7), (18,15), (3,2), (6,4), (11,8), (17,14), (12,9), (1,1), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3), (8,6), (20,18), (2,2)]⟩,
  ⟨(465951/27200), [(10,7), (17,14), (11,8), (16,13), (12,9), (15,12), (6,4), (13,10), (14,11), (21,19), (3,2), (1,1), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2), (9,7), (18,16), (5,4)]⟩,
  ⟨(85703/4800), [(12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (7,5), (19,17), (1,1), (4,3), (8,6), (18,16), (9,7), (17,15), (2,2), (10,8), (5,4), (16,14), (21,20), (11,9), (15,13)]⟩,
  ⟨(498149/27200), [(6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (8,6), (17,15), (4,3), (21,20), (9,7), (16,14), (10,8), (15,13), (11,9), (14,12), (5,4), (12,10), (13,11), (20,19), (2,2)]⟩,
  ⟨(394211/20800), [(3,2), (7,5), (17,15), (21,20), (8,6), (16,14), (1,1), (4,3), (9,7), (15,13), (20,19), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2), (6,5), (18,17)]⟩,
  ⟨(216519/11200), [(21,20), (17,15), (7,5), (3,2), (16,14), (8,6), (15,13), (20,19), (9,7), (1,1), (4,3), (14,12), (10,8), (13,11), (11,9), (12,10), (19,18), (5,4), (2,2), (18,17), (6,5)]⟩,
  ⟨(530347/27200), [(7,5), (16,14), (3,2), (20,19), (8,6), (15,13), (9,7), (14,12), (10,8), (13,11), (4,3), (11,9), (12,10), (19,18), (1,1), (5,4), (18,17), (2,2), (21,21), (6,5), (17,16)]⟩,
  ⟨(32089/1600), [(3,2), (8,6), (14,12), (9,7), (19,18), (13,11), (10,8), (12,10), (11,9), (4,3), (1,1), (18,17), (21,21), (5,4), (17,16), (2,2), (6,5), (16,15), (20,20), (7,6), (15,14)]⟩,
  ⟨(111991/5440), [(3,2), (13,11), (9,7), (12,10), (10,8), (11,9), (18,17), (21,21), (4,3), (1,1), (17,16), (5,4), (20,20), (16,15), (6,5), (2,2), (15,14), (7,6), (19,19), (14,13), (8,7)]⟩,
  ⟨(33983/1600), [(17,16), (20,20), (4,3), (16,15), (1,1), (5,4), (15,14), (19,19), (6,5), (14,13), (2,2), (7,6), (13,12), (8,7), (18,18), (21,22), (12,11), (9,8), (11,10), (10,9), (3,3)]⟩,
  ⟨(592153/27200), [(16,15), (4,3), (19,19), (15,14), (5,4), (1,1), (14,13), (6,5), (21,22), (18,18), (13,12), (7,6), (2,2), (12,11), (8,7), (11,10), (9,8), (10,9), (17,17), (20,21), (3,3)]⟩
]
private theorem ramseyMidpoint22Paths2_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (592153/27200) (⟨0, by decide⟩ : Fin 22) (74339/4800)
      ramseyMidpoint22Paths2 = true := by decide +kernel

private def ramseyMidpoint22Paths3 : List (RamseyCell 22) := [
  ⟨(69831/3200), [(15,14), (4,3), (21,22), (14,13), (5,4), (18,18), (1,1), (13,12), (6,5), (12,11), (7,6), (11,10), (8,7), (17,17), (2,2), (10,9), (9,8), (20,21), (16,16), (3,3), (19,20)]⟩,
  ⟨(252001/11200), [(4,3), (14,13), (18,18), (5,4), (13,12), (1,1), (6,5), (12,11), (20,21), (17,17), (7,6), (11,10), (8,7), (10,9), (9,8), (2,2), (16,16), (19,20), (3,3), (15,15), (21,23)]⟩,
  ⟨(36957/1600), [(17,17), (5,4), (12,11), (6,5), (11,10), (7,6), (10,9), (1,1), (8,7), (9,8), (16,16), (19,20), (21,23), (2,2), (15,15), (18,19), (3,3), (14,14), (4,4), (13,13), (20,22)]⟩,
  ⟨(60659/2560), [(16,16), (6,5), (10,9), (7,6), (21,23), (9,8), (8,7), (1,1), (15,15), (18,19), (2,2), (14,14), (20,22), (3,3), (17,18), (13,13), (4,4), (12,12), (5,5), (19,21), (11,11)]⟩,
  ⟨(38851/1600), [(7,6), (8,7), (15,15), (18,19), (20,22), (1,1), (14,14), (17,18), (2,2), (13,13), (3,3), (12,12), (19,21), (16,17), (21,24), (4,4), (11,11), (5,5), (10,10), (6,6), (9,9)]⟩,
  ⟨(318447/12800), [(14,14), (17,18), (1,1), (13,13), (19,21), (21,24), (2,2), (16,17), (12,12), (3,3), (11,11), (4,4), (18,20), (10,10), (15,16), (5,5), (9,9), (6,6), (20,23), (8,8), (7,7)]⟩,
  ⟨(8149/320), [(13,13), (21,24), (16,17), (1,1), (12,12), (2,2), (11,11), (18,20), (15,16), (20,23), (3,3), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (7,7), (14,15), (17,19), (19,22)]⟩,
  ⟨(333599/12800), [(12,12), (18,20), (20,23), (1,1), (15,16), (11,11), (2,2), (10,10), (3,3), (17,19), (9,9), (14,15), (4,4), (8,8), (21,25), (5,5), (19,22), (7,7), (6,6), (13,14), (16,18)]⟩,
  ⟨(42639/1600), [(11,11), (1,1), (10,10), (17,19), (14,15), (21,25), (19,22), (2,2), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (13,14), (16,18), (18,21), (12,13), (20,24), (15,17)]⟩,
  ⟨(131159/4800), [(10,10), (1,1), (9,9), (16,18), (2,2), (8,8), (13,14), (3,3), (7,7), (20,24), (18,21), (4,4), (6,6), (5,5), (12,13), (15,17), (11,12), (21,26), (17,20), (19,23), (14,16)]⟩,
  ⟨(44533/1600), [(9,9), (1,1), (16,18), (13,14), (8,8), (2,2), (20,24), (18,21), (7,7), (3,3), (6,6), (4,4), (5,5), (12,13), (15,17), (21,26), (11,12), (17,20), (19,23), (14,16), (10,11)]⟩,
  ⟨(591187/20800), [(8,8), (1,1), (7,7), (2,2), (12,13), (6,6), (15,17), (3,3), (5,5), (4,4), (21,26), (17,20), (19,23), (11,12), (14,16), (10,11), (16,19), (20,25), (9,10), (18,22), (13,15)]⟩
]
private theorem ramseyMidpoint22Paths3_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (591187/20800) (⟨0, by decide⟩ : Fin 22) (592153/27200)
      ramseyMidpoint22Paths3 = true := by decide +kernel

private def ramseyMidpoint22Paths4 : List (RamseyCell 22) := [
  ⟨(47113/1600), [(6,6), (1,1), (5,5), (2,2), (11,12), (4,4), (3,3), (14,16), (20,25), (16,19), (18,22), (10,11), (13,15), (9,10), (21,27), (15,18), (8,9), (19,24), (12,14), (17,21), (7,8)]⟩,
  ⟨(532473/17600), [(18,22), (16,19), (5,5), (1,1), (4,4), (2,2), (3,3), (10,11), (21,27), (13,15), (19,24), (9,10), (15,18), (17,21), (12,14), (8,9), (7,8), (20,26), (14,17), (11,13), (6,7)]⟩,
  ⟨(49667/1600), [(4,4), (1,1), (3,3), (17,21), (15,18), (2,2), (9,10), (20,26), (12,14), (8,9), (18,23), (14,17), (16,20), (7,8), (21,28), (11,13), (6,7), (5,6), (19,25), (13,16), (10,12)]⟩,
  ⟨(51047/1600), [(2,2), (1,1), (18,23), (21,28), (14,17), (16,20), (8,9), (11,13), (19,25), (7,8), (13,16), (17,22), (6,7), (15,19), (10,12), (20,27), (5,6), (4,5), (9,11), (3,4), (12,15)]⟩,
  ⟨(51993/1600), [(1,1), (8,9), (19,25), (11,13), (17,22), (7,8), (13,16), (15,19), (20,27), (10,12), (6,7), (5,6), (21,29), (18,24), (12,15), (9,11), (4,5), (16,21), (14,18), (3,4), (2,3)]⟩,
  ⟨33, [(17,22), (20,27), (13,16), (15,19), (7,8), (10,12), (21,29), (18,24), (6,7), (12,15), (16,21), (5,6), (14,18), (9,11), (19,26), (4,5), (3,4), (8,10), (2,3), (11,14), (1,2)]⟩
]
private theorem ramseyMidpoint22Paths4_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (591187/20800)
      ramseyMidpoint22Paths4 = true := by decide +kernel

private def ramseyMidpoint22Join0 := ramseyMidpoint22Paths0 ++ ramseyMidpoint22Paths1
private theorem ramseyMidpoint22Join0_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (74339/4800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint22Join0 = true := ramseyCellCheck_append ramseyMidpoint22Paths0_checked ramseyMidpoint22Paths1_checked

private def ramseyMidpoint22Join1 := ramseyMidpoint22Paths2 ++ ramseyMidpoint22Paths3
private theorem ramseyMidpoint22Join1_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (591187/20800) (⟨0, by decide⟩ : Fin 22) (74339/4800)
      ramseyMidpoint22Join1 = true := ramseyCellCheck_append ramseyMidpoint22Paths2_checked ramseyMidpoint22Paths3_checked

private def ramseyMidpoint22Join2 := ramseyMidpoint22Join0 ++ ramseyMidpoint22Join1
private theorem ramseyMidpoint22Join2_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (591187/20800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint22Join2 = true := ramseyCellCheck_append ramseyMidpoint22Join0_checked ramseyMidpoint22Join1_checked

private def ramseyMidpoint22Join3 := ramseyMidpoint22Join2 ++ ramseyMidpoint22Paths4
private theorem ramseyMidpoint22Join3_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint22Join3 = true := ramseyCellCheck_append ramseyMidpoint22Join2_checked ramseyMidpoint22Paths4_checked

private theorem ramseyMidpoint22 : ramseyMaxGap 33 22 (947/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint22Join3_checked
  have h := ramseyBound_of_numericCover 33 (947/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab22 :
    ∀ u ∈ Set.Icc ((47/80) : ℝ) (477/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (47/80) (477/800)
  convert ramseyMidpoint22 using 1 <;> norm_num

private def ramseyMidpoint23Paths0 : List (RamseyCell 22) := [
  ⟨(6007/8320), [(7,1), (10,2), (16,5), (12,3), (19,7), (6,1), (14,4), (9,2), (5,1), (20,8), (17,6), (4,1), (11,3), (8,2), (15,5), (3,1), (21,9), (13,4), (2,1), (18,7), (1,1)]⟩,
  ⟨(7299/5120), [(14,4), (12,3), (20,8), (6,1), (17,6), (9,2), (21,9), (5,1), (15,5), (11,3), (13,4), (4,1), (18,7), (8,2), (3,1), (2,1), (16,6), (10,3), (19,8), (7,2), (1,1)]⟩,
  ⟨(13263/6400), [(6,1), (9,2), (15,5), (18,7), (11,3), (13,4), (5,1), (8,2), (19,8), (4,1), (16,6), (10,3), (3,1), (20,9), (14,5), (7,2), (12,4), (2,1), (17,7), (21,10), (1,1)]⟩,
  ⟨(13427/5120), [(13,4), (11,3), (19,8), (5,1), (16,6), (8,2), (20,9), (4,1), (14,5), (10,3), (12,4), (21,10), (17,7), (3,1), (7,2), (2,1), (1,1), (15,6), (9,3), (18,8), (6,2)]⟩,
  ⟨(20923/6400), [(5,1), (8,2), (21,10), (14,5), (17,7), (10,3), (12,4), (4,1), (7,2), (18,8), (3,1), (15,6), (9,3), (2,1), (19,9), (13,5), (6,2), (11,4), (1,1), (16,7), (20,10)]⟩,
  ⟨(1591/384), [(12,4), (10,3), (18,8), (15,6), (4,1), (7,2), (19,9), (13,5), (3,1), (9,3), (20,10), (16,7), (11,4), (21,11), (6,2), (2,1), (1,1), (17,8), (14,6), (8,3), (5,2)]⟩,
  ⟨(23987/5120), [(15,6), (19,9), (20,10), (4,1), (7,2), (13,5), (16,7), (21,11), (9,3), (11,4), (3,1), (6,2), (17,8), (14,6), (2,1), (8,3), (18,9), (12,5), (1,1), (5,2), (10,4)]⟩,
  ⟨(51421/9600), [(7,2), (4,1), (11,4), (9,3), (17,8), (14,6), (3,1), (18,9), (6,2), (12,5), (19,10), (2,1), (8,3), (15,7), (10,4), (20,11), (5,2), (1,1), (21,12), (16,8), (13,6)]⟩,
  ⟨(23111/3840), [(4,1), (18,9), (14,6), (19,10), (20,11), (6,2), (3,1), (12,5), (15,7), (21,12), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3), (11,5), (9,4)]⟩,
  ⟨(64771/9600), [(21,12), (15,7), (12,5), (6,2), (3,1), (10,4), (16,8), (8,3), (13,6), (17,9), (2,1), (5,2), (18,10), (11,5), (7,3), (14,7), (1,1), (9,4), (19,11), (20,12), (4,2)]⟩,
  ⟨(38979/5120), [(6,2), (17,9), (8,3), (13,6), (3,1), (18,10), (19,11), (20,12), (14,7), (11,5), (21,13), (5,2), (2,1), (9,4), (7,3), (15,8), (12,6), (1,1), (4,2), (16,9), (10,5)]⟩,
  ⟨(12013/1408), [(14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (7,3), (2,1), (16,9), (12,6), (17,10), (18,11), (4,2), (1,1), (10,5), (13,7), (19,12), (20,13), (21,14), (6,3), (8,4)]⟩
]
private theorem ramseyMidpoint23Paths0_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (12013/1408) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Paths0 = true := by decide +kernel

private def ramseyMidpoint23Paths1 : List (RamseyCell 22) := [
  ⟨(53369/5760), [(3,1), (9,4), (12,6), (17,10), (5,2), (7,3), (18,11), (19,12), (21,14), (20,13), (2,1), (13,7), (10,5), (4,2), (14,8), (8,4), (1,1), (6,3), (11,6), (15,9), (16,10)]⟩,
  ⟨(108653/10880), [(7,3), (5,2), (13,7), (10,5), (2,1), (14,8), (8,4), (4,2), (15,9), (6,3), (11,6), (1,1), (16,10), (17,11), (12,7), (18,12), (9,5), (21,15), (19,13), (20,14), (3,2)]⟩,
  ⟨(76917/7040), [(10,5), (15,9), (16,10), (2,1), (8,4), (11,6), (21,15), (17,11), (20,14), (18,12), (19,13), (4,2), (6,3), (12,7), (1,1), (9,5), (13,8), (3,2), (7,4), (5,3), (14,9)]⟩,
  ⟨(13519/1152), [(8,4), (2,1), (12,7), (6,3), (4,2), (9,5), (13,8), (14,9), (1,1), (7,4), (10,6), (15,10), (21,16), (3,2), (5,3), (16,11), (20,15), (17,12), (19,14), (18,13), (11,7)]⟩,
  ⟨(24041/1920), [(12,7), (6,3), (13,8), (2,1), (9,5), (4,2), (14,9), (21,16), (15,10), (20,15), (16,11), (19,14), (10,6), (17,12), (18,13), (7,4), (1,1), (5,3), (3,2), (11,7), (8,5)]⟩,
  ⟨(15631/1152), [(4,2), (2,1), (10,6), (7,4), (11,7), (5,3), (1,1), (12,8), (21,17), (3,2), (8,5), (13,9), (20,16), (14,10), (19,15), (15,11), (9,6), (18,14), (6,4), (16,12), (17,13)]⟩,
  ⟨(16259/1152), [(4,2), (2,1), (10,6), (7,4), (11,7), (21,17), (12,8), (5,3), (1,1), (8,5), (3,2), (20,16), (13,9), (19,15), (14,10), (18,14), (15,11), (17,13), (16,12), (9,6), (6,4)]⟩,
  ⟨(158991/10880), [(7,4), (2,1), (12,8), (19,15), (13,9), (18,14), (14,10), (17,13), (8,5), (15,11), (16,12), (5,3), (3,2), (1,1), (9,6), (6,4), (10,7), (21,18), (4,3), (11,8), (20,17)]⟩,
  ⟨(88189/5760), [(2,1), (13,9), (17,13), (14,10), (16,12), (15,11), (8,5), (5,3), (9,6), (21,18), (3,2), (1,1), (6,4), (10,7), (20,17), (11,8), (19,16), (4,3), (7,5), (12,9), (18,15)]⟩,
  ⟨(172013/10880), [(8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (10,7), (19,16), (6,4), (1,1), (11,8), (18,15), (12,9), (17,14), (13,10), (16,13), (7,5), (14,11), (15,12), (4,3), (2,2)]⟩,
  ⟨(95083/5760), [(5,3), (9,6), (19,16), (10,7), (18,15), (3,2), (6,4), (11,8), (17,14), (1,1), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3), (8,6), (20,18), (2,2)]⟩,
  ⟨(37007/2176), [(10,7), (17,14), (11,8), (16,13), (12,9), (15,12), (6,4), (21,19), (13,10), (14,11), (3,2), (1,1), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2), (9,7), (18,16), (5,4)]⟩
]
private theorem ramseyMidpoint23Paths1_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (37007/2176) (⟨0, by decide⟩ : Fin 22) (12013/1408)
      ramseyMidpoint23Paths1 = true := by decide +kernel

private def ramseyMidpoint23Paths2 : List (RamseyCell 22) := [
  ⟨(101977/5760), [(15,12), (12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (7,5), (19,17), (1,1), (4,3), (8,6), (18,16), (9,7), (17,15), (2,2), (5,4), (10,8), (16,14), (21,20), (11,9)]⟩,
  ⟨(198057/10880), [(6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (8,6), (17,15), (4,3), (21,20), (9,7), (16,14), (10,8), (15,13), (11,9), (14,12), (5,4), (20,19), (12,10), (13,11), (2,2)]⟩,
  ⟨(108871/5760), [(3,2), (7,5), (21,20), (17,15), (8,6), (16,14), (1,1), (4,3), (9,7), (15,13), (20,19), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2), (6,5), (18,17)]⟩,
  ⟨(86109/4480), [(7,5), (16,14), (3,2), (20,19), (8,6), (15,13), (9,7), (14,12), (10,8), (13,11), (4,3), (1,1), (11,9), (19,18), (12,10), (5,4), (18,17), (2,2), (21,21), (6,5), (17,16)]⟩,
  ⟨(211079/10880), [(7,5), (16,14), (3,2), (20,19), (8,6), (15,13), (9,7), (14,12), (10,8), (13,11), (4,3), (19,18), (11,9), (12,10), (1,1), (5,4), (18,17), (2,2), (21,21), (6,5), (17,16)]⟩,
  ⟨(191491/9600), [(3,2), (8,6), (14,12), (19,18), (9,7), (13,11), (10,8), (12,10), (11,9), (4,3), (1,1), (18,17), (21,21), (5,4), (17,16), (2,2), (6,5), (16,15), (20,20), (7,6), (15,14)]⟩,
  ⟨(222351/10880), [(3,2), (9,7), (12,10), (10,8), (11,9), (18,17), (21,21), (4,3), (1,1), (17,16), (5,4), (20,20), (16,15), (6,5), (2,2), (15,14), (7,6), (19,19), (14,13), (8,7), (13,12)]⟩,
  ⟨(202981/9600), [(17,16), (20,20), (4,3), (16,15), (1,1), (5,4), (15,14), (19,19), (6,5), (14,13), (2,2), (7,6), (13,12), (8,7), (21,22), (18,18), (12,11), (9,8), (11,10), (10,9), (3,3)]⟩,
  ⟨(235373/10880), [(16,15), (4,3), (19,19), (15,14), (5,4), (1,1), (14,13), (6,5), (21,22), (18,18), (13,12), (7,6), (2,2), (12,11), (8,7), (11,10), (9,8), (10,9), (17,17), (20,21), (3,3)]⟩,
  ⟨(27707/1280), [(15,14), (4,3), (21,22), (14,13), (5,4), (18,18), (1,1), (13,12), (6,5), (12,11), (7,6), (11,10), (8,7), (17,17), (2,2), (10,9), (9,8), (20,21), (16,16), (3,3), (19,20)]⟩,
  ⟨(267983/12160), [(15,14), (4,3), (21,22), (14,13), (5,4), (18,18), (1,1), (13,12), (6,5), (12,11), (7,6), (11,10), (8,7), (17,17), (2,2), (10,9), (20,21), (9,8), (16,16), (3,3), (19,20)]⟩,
  ⟨(20413/896), [(4,3), (13,12), (5,4), (20,21), (17,17), (12,11), (6,5), (1,1), (11,10), (7,6), (10,9), (8,7), (9,8), (16,16), (2,2), (19,20), (15,15), (3,3), (21,23), (18,19), (14,14)]⟩
]
private theorem ramseyMidpoint23Paths2_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (20413/896) (⟨0, by decide⟩ : Fin 22) (37007/2176)
      ramseyMidpoint23Paths2 = true := by decide +kernel

private def ramseyMidpoint23Paths3 : List (RamseyCell 22) := [
  ⟨(196087/8320), [(5,4), (11,10), (19,20), (6,5), (16,16), (10,9), (7,6), (9,8), (8,7), (1,1), (21,23), (15,15), (18,19), (2,2), (14,14), (20,22), (3,3), (13,13), (17,18), (4,4), (12,12)]⟩,
  ⟨(295669/12160), [(15,15), (7,6), (8,7), (18,19), (20,22), (1,1), (14,14), (17,18), (2,2), (13,13), (19,21), (3,3), (12,12), (16,17), (21,24), (4,4), (11,11), (5,5), (10,10), (6,6), (9,9)]⟩,
  ⟨(126851/5120), [(14,14), (17,18), (1,1), (13,13), (19,21), (21,24), (2,2), (16,17), (12,12), (3,3), (11,11), (4,4), (18,20), (10,10), (15,16), (5,5), (9,9), (6,6), (20,23), (8,8), (7,7)]⟩,
  ⟨(277613/10880), [(13,13), (16,17), (1,1), (12,12), (18,20), (2,2), (11,11), (15,16), (20,23), (3,3), (10,10), (4,4), (9,9), (5,5), (8,8), (14,15), (6,6), (7,7), (17,19), (19,22), (21,25)]⟩,
  ⟨(132979/5120), [(12,12), (18,20), (20,23), (1,1), (15,16), (11,11), (2,2), (10,10), (3,3), (17,19), (9,9), (14,15), (4,4), (8,8), (21,25), (5,5), (19,22), (7,7), (6,6), (13,14), (16,18)]⟩,
  ⟨(58127/2176), [(11,11), (17,19), (1,1), (10,10), (21,25), (14,15), (19,22), (2,2), (9,9), (3,3), (8,8), (4,4), (7,7), (13,14), (5,5), (6,6), (16,18), (18,21), (20,24), (12,13), (15,17)]⟩,
  ⟨(157129/5760), [(10,10), (1,1), (9,9), (16,18), (2,2), (8,8), (13,14), (3,3), (7,7), (20,24), (18,21), (4,4), (6,6), (5,5), (12,13), (15,17), (11,12), (21,26), (17,20), (19,23), (14,16)]⟩,
  ⟨(89973/3200), [(20,24), (13,14), (18,21), (8,8), (1,1), (7,7), (2,2), (6,6), (3,3), (12,13), (5,5), (4,4), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16), (10,11), (16,19), (9,10)]⟩,
  ⟨(203747/7040), [(21,26), (15,17), (12,13), (7,7), (1,1), (19,23), (17,20), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (14,16), (20,25), (10,11), (16,19), (18,22), (13,15), (9,10), (8,9)]⟩,
  ⟨(114923/3840), [(11,12), (18,22), (5,5), (1,1), (16,19), (4,4), (2,2), (3,3), (10,11), (21,27), (13,15), (9,10), (19,24), (15,18), (17,21), (12,14), (8,9), (7,8), (20,26), (14,17), (6,7)]⟩,
  ⟨(293371/9600), [(4,4), (1,1), (10,11), (13,15), (3,3), (2,2), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (14,17), (18,23), (7,8), (16,20), (11,13), (21,28), (6,7), (5,6)]⟩,
  ⟨(220599/7040), [(3,3), (1,1), (2,2), (20,26), (9,10), (12,14), (18,23), (8,9), (14,17), (21,28), (16,20), (11,13), (7,8), (6,7), (19,25), (13,16), (10,12), (5,6), (17,22), (15,19), (4,5)]⟩
]
private theorem ramseyMidpoint23Paths3_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (220599/7040) (⟨0, by decide⟩ : Fin 22) (20413/896)
      ramseyMidpoint23Paths3 = true := by decide +kernel

private def ramseyMidpoint23Paths4 : List (RamseyCell 22) := [
  ⟨(12337/384), [(2,2), (1,1), (16,20), (14,17), (8,9), (19,25), (11,13), (7,8), (17,22), (13,16), (15,19), (6,7), (20,27), (10,12), (5,6), (4,5), (18,24), (12,15), (21,29), (9,11), (3,4)]⟩,
  ⟨(316351/9600), [(17,22), (20,27), (13,16), (15,19), (7,8), (10,12), (21,29), (18,24), (6,7), (12,15), (16,21), (5,6), (14,18), (9,11), (19,26), (4,5), (3,4), (2,3), (8,10), (11,14), (1,2)]⟩,
  ⟨33, [(15,19), (13,16), (21,29), (7,8), (18,24), (10,12), (6,7), (16,21), (12,15), (14,18), (5,6), (19,26), (9,11), (4,5), (3,4), (17,23), (11,14), (20,28), (8,10), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint23Paths4_checked :
    ramseyCellCheck 33 (383/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (220599/7040)
      ramseyMidpoint23Paths4 = true := by decide +kernel

private def ramseyMidpoint23Join0 := ramseyMidpoint23Paths0 ++ ramseyMidpoint23Paths1
private theorem ramseyMidpoint23Join0_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (37007/2176) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Join0 = true := ramseyCellCheck_append ramseyMidpoint23Paths0_checked ramseyMidpoint23Paths1_checked

private def ramseyMidpoint23Join1 := ramseyMidpoint23Paths2 ++ ramseyMidpoint23Paths3
private theorem ramseyMidpoint23Join1_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (220599/7040) (⟨0, by decide⟩ : Fin 22) (37007/2176)
      ramseyMidpoint23Join1 = true := ramseyCellCheck_append ramseyMidpoint23Paths2_checked ramseyMidpoint23Paths3_checked

private def ramseyMidpoint23Join2 := ramseyMidpoint23Join0 ++ ramseyMidpoint23Join1
private theorem ramseyMidpoint23Join2_checked :
    ramseyCellCheck 33 (383/640) (2483/320) (220599/7040) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Join2 = true := ramseyCellCheck_append ramseyMidpoint23Join0_checked ramseyMidpoint23Join1_checked

private def ramseyMidpoint23Join3 := ramseyMidpoint23Join2 ++ ramseyMidpoint23Paths4
private theorem ramseyMidpoint23Join3_checked :
    ramseyCellCheck 33 (383/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint23Join3 = true := ramseyCellCheck_append ramseyMidpoint23Join2_checked ramseyMidpoint23Paths4_checked

private theorem ramseyMidpoint23 : ramseyMaxGap 33 22 (383/640) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint23Join3_checked
  have h := ramseyBound_of_numericCover 33 (383/640) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab23 :
    ∀ u ∈ Set.Icc ((477/800) : ℝ) (961/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (477/800) (961/1600)
  convert ramseyMidpoint23 using 1 <;> norm_num

private def ramseyMidpoint24Paths0 : List (RamseyCell 22) := [
  ⟨(26213/41600), [(7,1), (10,2), (16,5), (19,7), (12,3), (6,1), (14,4), (9,2), (5,1), (20,8), (17,6), (4,1), (11,3), (8,2), (15,5), (3,1), (21,9), (13,4), (2,1), (18,7), (1,1)]⟩,
  ⟨(33583/25600), [(14,4), (12,3), (20,8), (6,1), (17,6), (9,2), (21,9), (5,1), (15,5), (11,3), (13,4), (4,1), (18,7), (8,2), (3,1), (2,1), (16,6), (10,3), (19,8), (7,2), (1,1)]⟩,
  ⟨(12647/6400), [(6,1), (9,2), (15,5), (18,7), (11,3), (13,4), (5,1), (8,2), (19,8), (4,1), (16,6), (10,3), (3,1), (20,9), (14,5), (7,2), (12,4), (2,1), (17,7), (21,10), (1,1)]⟩,
  ⟨(26857/9600), [(11,3), (19,8), (16,6), (5,1), (8,2), (20,9), (14,5), (4,1), (21,10), (10,3), (17,7), (12,4), (7,2), (3,1), (2,1), (18,8), (15,6), (9,3), (1,1), (6,2), (13,5)]⟩,
  ⟨(86383/25600), [(21,10), (5,1), (8,2), (14,5), (17,7), (10,3), (12,4), (4,1), (18,8), (7,2), (15,6), (3,1), (19,9), (9,3), (13,5), (2,1), (11,4), (6,2), (16,7), (20,10), (1,1)]⟩,
  ⟨(38797/9600), [(5,1), (12,4), (10,3), (18,8), (15,6), (4,1), (19,9), (7,2), (13,5), (3,1), (20,10), (9,3), (16,7), (11,4), (21,11), (6,2), (2,1), (1,1), (17,8), (14,6), (8,3)]⟩,
  ⟨(117247/25600), [(15,6), (19,9), (20,10), (4,1), (7,2), (13,5), (21,11), (16,7), (9,3), (11,4), (3,1), (6,2), (17,8), (14,6), (2,1), (18,9), (8,3), (1,1), (12,5), (5,2), (10,4)]⟩,
  ⟨(50371/9600), [(7,2), (4,1), (11,4), (9,3), (17,8), (14,6), (3,1), (18,9), (6,2), (12,5), (19,10), (2,1), (8,3), (15,7), (10,4), (20,11), (5,2), (1,1), (21,12), (16,8), (13,6)]⟩,
  ⟨(114379/19200), [(4,1), (18,9), (14,6), (19,10), (20,11), (6,2), (3,1), (12,5), (15,7), (21,12), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3), (11,5), (9,4)]⟩,
  ⟨(63973/9600), [(15,7), (12,5), (6,2), (3,1), (10,4), (16,8), (8,3), (13,6), (17,9), (2,1), (5,2), (18,10), (11,5), (14,7), (7,3), (19,11), (1,1), (9,4), (20,12), (21,13), (4,2)]⟩,
  ⟨(187903/25600), [(10,4), (6,2), (17,9), (8,3), (13,6), (3,1), (18,10), (19,11), (14,7), (11,5), (20,12), (5,2), (21,13), (2,1), (9,4), (7,3), (15,8), (1,1), (12,6), (4,2), (16,9)]⟩,
  ⟨(75547/9600), [(8,3), (19,11), (20,12), (21,13), (3,1), (14,7), (11,5), (5,2), (15,8), (9,4), (2,1), (7,3), (12,6), (16,9), (1,1), (4,2), (17,10), (10,5), (13,7), (18,11), (6,3)]⟩
]
private theorem ramseyMidpoint24Paths0_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (75547/9600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Paths0 = true := by decide +kernel

private def ramseyMidpoint24Paths1 : List (RamseyCell 22) := [
  ⟨(192973/22400), [(11,5), (3,1), (15,8), (9,4), (5,2), (16,9), (7,3), (12,6), (2,1), (17,10), (18,11), (19,12), (13,7), (10,5), (20,13), (21,14), (4,2), (1,1), (8,4), (6,3), (14,8)]⟩,
  ⟨(240703/25600), [(3,1), (9,4), (17,10), (12,6), (5,2), (18,11), (7,3), (21,14), (19,12), (20,13), (13,7), (2,1), (10,5), (14,8), (4,2), (8,4), (1,1), (6,3), (11,6), (15,9), (16,10)]⟩,
  ⟨(96667/9600), [(7,3), (5,2), (13,7), (10,5), (14,8), (2,1), (8,4), (15,9), (4,2), (11,6), (6,3), (16,10), (1,1), (17,11), (21,15), (18,12), (20,14), (19,13), (12,7), (9,5), (3,2)]⟩,
  ⟨(20837/1920), [(10,5), (15,9), (16,10), (2,1), (8,4), (21,15), (11,6), (17,11), (20,14), (18,12), (19,13), (4,2), (6,3), (12,7), (1,1), (9,5), (13,8), (3,2), (7,4), (5,3), (14,9)]⟩,
  ⟨(333517/28800), [(11,6), (8,4), (2,1), (12,7), (6,3), (4,2), (9,5), (13,8), (14,9), (1,1), (7,4), (10,6), (15,10), (21,16), (3,2), (5,3), (16,11), (20,15), (17,12), (19,14), (18,13)]⟩,
  ⟨(119449/9600), [(12,7), (6,3), (2,1), (13,8), (4,2), (9,5), (21,16), (14,9), (20,15), (15,10), (19,14), (16,11), (10,6), (18,13), (17,12), (7,4), (1,1), (5,3), (3,2), (11,7), (8,5)]⟩,
  ⟨(554213/41600), [(9,5), (15,10), (18,13), (16,11), (17,12), (4,2), (2,1), (10,6), (7,4), (11,7), (5,3), (1,1), (3,2), (12,8), (8,5), (21,17), (13,9), (20,16), (14,10), (19,15), (6,4)]⟩,
  ⟨(402317/28800), [(4,2), (2,1), (10,6), (7,4), (11,7), (21,17), (12,8), (5,3), (1,1), (20,16), (8,5), (3,2), (13,9), (19,15), (14,10), (18,14), (15,11), (17,13), (16,12), (9,6), (6,4)]⟩,
  ⟨(157801/10880), [(2,1), (11,7), (7,4), (20,16), (12,8), (19,15), (13,9), (18,14), (5,3), (8,5), (14,10), (17,13), (15,11), (16,12), (3,2), (1,1), (9,6), (6,4), (10,7), (21,18), (4,3)]⟩,
  ⟨(437039/28800), [(2,1), (13,9), (17,13), (14,10), (16,12), (15,11), (8,5), (5,3), (9,6), (21,18), (3,2), (1,1), (6,4), (10,7), (20,17), (11,8), (19,16), (4,3), (7,5), (12,9), (18,15)]⟩,
  ⟨(854591/54400), [(8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (1,1), (10,7), (6,4), (19,16), (11,8), (18,15), (12,9), (17,14), (4,3), (7,5), (13,10), (16,13), (14,11), (15,12), (2,2)]⟩,
  ⟨(471761/28800), [(5,3), (9,6), (19,16), (10,7), (18,15), (3,2), (6,4), (11,8), (17,14), (1,1), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3), (8,6), (20,18), (2,2)]⟩
]
private theorem ramseyMidpoint24Paths1_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (471761/28800) (⟨0, by decide⟩ : Fin 22) (75547/9600)
      ramseyMidpoint24Paths1 = true := by decide +kernel

private def ramseyMidpoint24Paths2 : List (RamseyCell 22) := [
  ⟨(920177/54400), [(5,3), (10,7), (17,14), (11,8), (16,13), (12,9), (15,12), (6,4), (21,19), (3,2), (13,10), (14,11), (1,1), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2), (9,7), (18,16)]⟩,
  ⟨(506483/28800), [(11,8), (15,12), (12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (7,5), (19,17), (1,1), (4,3), (8,6), (18,16), (9,7), (17,15), (2,2), (5,4), (10,8), (21,20), (16,14)]⟩,
  ⟨(985763/54400), [(6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (8,6), (17,15), (4,3), (21,20), (9,7), (16,14), (10,8), (15,13), (5,4), (2,2), (11,9), (14,12), (12,10), (20,19), (13,11)]⟩,
  ⟨(108241/5760), [(3,2), (21,20), (7,5), (17,15), (8,6), (16,14), (1,1), (4,3), (9,7), (15,13), (20,19), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2), (6,5), (18,17)]⟩,
  ⟨(428879/22400), [(7,5), (16,14), (3,2), (20,19), (8,6), (15,13), (9,7), (14,12), (4,3), (1,1), (10,8), (13,11), (11,9), (19,18), (12,10), (5,4), (18,17), (2,2), (21,21), (6,5), (17,16)]⟩,
  ⟨(1188257/60800), [(16,14), (7,5), (20,19), (3,2), (15,13), (8,6), (14,12), (9,7), (13,11), (10,8), (19,18), (4,3), (1,1), (12,10), (11,9), (18,17), (5,4), (21,21), (2,2), (17,16), (6,5)]⟩,
  ⟨(190693/9600), [(3,2), (8,6), (14,12), (19,18), (9,7), (13,11), (10,8), (12,10), (11,9), (4,3), (1,1), (18,17), (21,21), (5,4), (17,16), (2,2), (6,5), (20,20), (16,15), (7,6), (15,14)]⟩,
  ⟨(221161/10880), [(8,6), (3,2), (13,11), (9,7), (12,10), (10,8), (11,9), (18,17), (21,21), (4,3), (1,1), (17,16), (5,4), (20,20), (16,15), (2,2), (6,5), (15,14), (7,6), (19,19), (14,13)]⟩,
  ⟨(91177/4480), [(18,17), (10,8), (21,21), (11,9), (4,3), (17,16), (1,1), (20,20), (5,4), (16,15), (6,5), (15,14), (2,2), (19,19), (7,6), (14,13), (8,7), (13,12), (9,8), (12,11), (3,3)]⟩,
  ⟨(1261559/60800), [(10,8), (17,16), (4,3), (20,20), (1,1), (16,15), (5,4), (15,14), (6,5), (19,19), (2,2), (14,13), (7,6), (13,12), (8,7), (12,11), (9,8), (18,18), (21,22), (3,3), (11,10)]⟩,
  ⟨(202267/9600), [(17,16), (20,20), (4,3), (16,15), (1,1), (5,4), (19,19), (15,14), (6,5), (14,13), (2,2), (7,6), (21,22), (13,12), (18,18), (8,7), (12,11), (9,8), (11,10), (10,9), (3,3)]⟩,
  ⟨(1171391/54400), [(16,15), (4,3), (19,19), (15,14), (1,1), (5,4), (14,13), (6,5), (21,22), (18,18), (13,12), (7,6), (2,2), (12,11), (8,7), (11,10), (9,8), (10,9), (17,17), (20,21), (3,3)]⟩
]
private theorem ramseyMidpoint24Paths2_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1171391/54400) (⟨0, by decide⟩ : Fin 22) (471761/28800)
      ramseyMidpoint24Paths2 = true := by decide +kernel

private def ramseyMidpoint24Paths3 : List (RamseyCell 22) := [
  ⟨(482891/22400), [(19,19), (4,3), (15,14), (21,22), (5,4), (14,13), (1,1), (18,18), (6,5), (13,12), (7,6), (12,11), (8,7), (11,10), (2,2), (17,17), (9,8), (20,21), (10,9), (3,3), (16,16)]⟩,
  ⟨(1334861/60800), [(15,14), (4,3), (21,22), (14,13), (5,4), (18,18), (1,1), (13,12), (6,5), (12,11), (7,6), (11,10), (8,7), (17,17), (2,2), (20,21), (10,9), (9,8), (16,16), (3,3), (19,20)]⟩,
  ⟨(650317/28800), [(14,13), (4,3), (13,12), (5,4), (20,21), (17,17), (1,1), (12,11), (6,5), (11,10), (7,6), (10,9), (8,7), (9,8), (16,16), (2,2), (19,20), (15,15), (3,3), (21,23), (18,19)]⟩,
  ⟨(1262549/54400), [(12,11), (5,4), (11,10), (6,5), (10,9), (7,6), (16,16), (1,1), (19,20), (9,8), (8,7), (21,23), (15,15), (2,2), (18,19), (14,14), (3,3), (20,22), (13,13), (4,4), (17,18)]⟩,
  ⟨(152959/6400), [(5,4), (21,23), (10,9), (6,5), (9,8), (7,6), (8,7), (15,15), (1,1), (18,19), (14,14), (2,2), (20,22), (17,18), (13,13), (3,3), (12,12), (4,4), (19,21), (16,17), (11,11)]⟩,
  ⟨(3143/128), [(20,22), (14,14), (1,1), (17,18), (13,13), (2,2), (19,21), (12,12), (21,24), (16,17), (3,3), (11,11), (4,4), (10,10), (5,5), (15,16), (18,20), (9,9), (6,6), (8,8), (7,7)]⟩,
  ⟨(6427/256), [(17,18), (13,13), (1,1), (19,21), (21,24), (16,17), (12,12), (2,2), (11,11), (3,3), (18,20), (15,16), (10,10), (4,4), (20,23), (9,9), (5,5), (8,8), (6,6), (7,7), (14,15)]⟩,
  ⟨(82433/3200), [(16,17), (12,12), (1,1), (18,20), (11,11), (2,2), (20,23), (15,16), (10,10), (3,3), (9,9), (4,4), (8,8), (5,5), (14,15), (17,19), (7,7), (6,6), (19,22), (21,25), (13,14)]⟩,
  ⟨(507127/19200), [(15,16), (11,11), (1,1), (10,10), (17,19), (21,25), (2,2), (14,15), (19,22), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (13,14), (16,18), (18,21), (20,24), (12,13)]⟩,
  ⟨(1651661/60800), [(14,15), (10,10), (1,1), (9,9), (2,2), (16,18), (8,8), (13,14), (3,3), (7,7), (20,24), (4,4), (18,21), (6,6), (5,5), (12,13), (15,17), (11,12), (21,26), (17,20), (19,23)]⟩,
  ⟨(536779/19200), [(9,9), (20,24), (18,21), (13,14), (1,1), (8,8), (2,2), (7,7), (3,3), (6,6), (12,13), (4,4), (5,5), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16), (10,11), (16,19)]⟩,
  ⟨(1015193/35200), [(21,26), (15,17), (12,13), (7,7), (1,1), (19,23), (17,20), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (14,16), (20,25), (10,11), (16,19), (18,22), (13,15), (9,10), (8,9)]⟩
]
private theorem ramseyMidpoint24Paths3_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1015193/35200) (⟨0, by decide⟩ : Fin 22) (1171391/54400)
      ramseyMidpoint24Paths3 = true := by decide +kernel

private def ramseyMidpoint24Paths4 : List (RamseyCell 22) := [
  ⟨(666961/22400), [(6,6), (11,12), (1,1), (5,5), (18,22), (16,19), (2,2), (4,4), (3,3), (10,11), (21,27), (13,15), (9,10), (19,24), (15,18), (17,21), (12,14), (8,9), (7,8), (20,26), (14,17)]⟩,
  ⟨(292237/9600), [(5,5), (1,1), (4,4), (10,11), (2,2), (3,3), (13,15), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (14,17), (7,8), (18,23), (16,20), (11,13), (21,28), (6,7)]⟩,
  ⟨(1099079/35200), [(3,3), (1,1), (2,2), (20,26), (9,10), (12,14), (18,23), (8,9), (14,17), (21,28), (16,20), (11,13), (7,8), (6,7), (19,25), (13,16), (10,12), (5,6), (17,22), (15,19), (4,5)]⟩,
  ⟨(307501/9600), [(2,2), (1,1), (16,20), (14,17), (8,9), (19,25), (11,13), (7,8), (17,22), (13,16), (15,19), (6,7), (20,27), (10,12), (5,6), (4,5), (18,24), (12,15), (21,29), (9,11), (3,4)]⟩,
  ⟨(834511/25600), [(1,1), (8,9), (11,13), (17,22), (20,27), (13,16), (15,19), (7,8), (10,12), (21,29), (6,7), (18,24), (12,15), (5,6), (16,21), (9,11), (14,18), (4,5), (19,26), (3,4), (2,3)]⟩,
  ⟨33, [(15,19), (13,16), (21,29), (7,8), (18,24), (10,12), (6,7), (16,21), (12,15), (14,18), (5,6), (19,26), (9,11), (4,5), (3,4), (17,23), (11,14), (20,28), (8,10), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint24Paths4_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (1015193/35200)
      ramseyMidpoint24Paths4 = true := by decide +kernel

private def ramseyMidpoint24Join0 := ramseyMidpoint24Paths0 ++ ramseyMidpoint24Paths1
private theorem ramseyMidpoint24Join0_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (471761/28800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Join0 = true := ramseyCellCheck_append ramseyMidpoint24Paths0_checked ramseyMidpoint24Paths1_checked

private def ramseyMidpoint24Join1 := ramseyMidpoint24Paths2 ++ ramseyMidpoint24Paths3
private theorem ramseyMidpoint24Join1_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1015193/35200) (⟨0, by decide⟩ : Fin 22) (471761/28800)
      ramseyMidpoint24Join1 = true := ramseyCellCheck_append ramseyMidpoint24Paths2_checked ramseyMidpoint24Paths3_checked

private def ramseyMidpoint24Join2 := ramseyMidpoint24Join0 ++ ramseyMidpoint24Join1
private theorem ramseyMidpoint24Join2_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) (1015193/35200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Join2 = true := ramseyCellCheck_append ramseyMidpoint24Join0_checked ramseyMidpoint24Join1_checked

private def ramseyMidpoint24Join3 := ramseyMidpoint24Join2 ++ ramseyMidpoint24Paths4
private theorem ramseyMidpoint24Join3_checked :
    ramseyCellCheck 33 (1929/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint24Join3 = true := ramseyCellCheck_append ramseyMidpoint24Join2_checked ramseyMidpoint24Paths4_checked

private theorem ramseyMidpoint24 : ramseyMaxGap 33 22 (1929/3200) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint24Join3_checked
  have h := ramseyBound_of_numericCover 33 (1929/3200) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab24 :
    ∀ u ∈ Set.Icc ((961/1600) : ℝ) (121/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (961/1600) (121/200)
  convert ramseyMidpoint24 using 1 <;> norm_num

private def ramseyMidpoint25Paths0 : List (RamseyCell 22) := [
  ⟨(1683/2560), [(7,1), (10,2), (16,5), (19,7), (12,3), (14,4), (6,1), (9,2), (20,8), (5,1), (17,6), (11,3), (4,1), (21,9), (15,5), (8,2), (13,4), (3,1), (18,7), (2,1), (1,1)]⟩,
  ⟨(1001/640), [(20,8), (17,6), (6,1), (21,9), (9,2), (5,1), (15,5), (11,3), (18,7), (13,4), (8,2), (4,1), (3,1), (19,8), (16,6), (10,3), (2,1), (7,2), (1,1), (14,5), (12,4)]⟩,
  ⟨(3397/1600), [(6,1), (9,2), (15,5), (18,7), (11,3), (13,4), (5,1), (19,8), (8,2), (16,6), (4,1), (20,9), (10,3), (3,1), (14,5), (12,4), (7,2), (21,10), (17,7), (2,1), (1,1)]⟩,
  ⟨(11691/4160), [(11,3), (19,8), (16,6), (5,1), (20,9), (8,2), (21,10), (14,5), (4,1), (10,3), (17,7), (12,4), (7,2), (3,1), (2,1), (18,8), (15,6), (9,3), (1,1), (6,2), (13,5)]⟩,
  ⟨(7337/2240), [(5,1), (8,2), (14,5), (17,7), (10,3), (12,4), (4,1), (18,8), (7,2), (15,6), (3,1), (19,9), (9,3), (13,5), (2,1), (11,4), (6,2), (20,10), (16,7), (1,1), (21,11)]⟩,
  ⟨(6157/1600), [(5,1), (12,4), (10,3), (18,8), (15,6), (4,1), (19,9), (7,2), (3,1), (13,5), (20,10), (9,3), (16,7), (11,4), (21,11), (6,2), (2,1), (1,1), (17,8), (14,6), (8,3)]⟩,
  ⟨(11283/2560), [(15,6), (19,9), (20,10), (4,1), (7,2), (13,5), (21,11), (16,7), (9,3), (11,4), (3,1), (17,8), (6,2), (2,1), (14,6), (18,9), (8,3), (1,1), (12,5), (5,2), (10,4)]⟩,
  ⟨(1551/320), [(16,7), (13,5), (7,2), (4,1), (11,4), (9,3), (17,8), (3,1), (14,6), (18,9), (6,2), (2,1), (12,5), (19,10), (8,3), (15,7), (10,4), (20,11), (5,2), (1,1), (21,12)]⟩,
  ⟨(8867/1600), [(11,4), (4,1), (9,3), (14,6), (18,9), (19,10), (3,1), (6,2), (12,5), (20,11), (15,7), (8,3), (21,12), (10,4), (2,1), (5,2), (16,8), (1,1), (13,6), (7,3), (17,9)]⟩,
  ⟨(15363/2560), [(4,1), (19,10), (20,11), (21,12), (15,7), (12,5), (6,2), (3,1), (10,4), (8,3), (16,8), (2,1), (13,6), (5,2), (17,9), (1,1), (11,5), (7,3), (18,10), (9,4), (14,7)]⟩,
  ⟨(10817/1600), [(12,5), (16,8), (6,2), (10,4), (3,1), (8,3), (13,6), (17,9), (18,10), (2,1), (5,2), (11,5), (19,11), (14,7), (20,12), (7,3), (9,4), (21,13), (1,1), (4,2), (15,8)]⟩,
  ⟨(12007/1600), [(6,2), (13,6), (8,3), (18,10), (3,1), (19,11), (20,12), (21,13), (14,7), (11,5), (5,2), (2,1), (9,4), (7,3), (15,8), (12,6), (1,1), (16,9), (4,2), (10,5), (17,10)]⟩
]
private theorem ramseyMidpoint25Paths0_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (12007/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Paths0 = true := by decide +kernel

private def ramseyMidpoint25Paths1 : List (RamseyCell 22) := [
  ⟨(13197/1600), [(14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (7,3), (2,1), (16,9), (12,6), (17,10), (18,11), (1,1), (4,2), (10,5), (13,7), (19,12), (20,13), (21,14), (6,3), (8,4)]⟩,
  ⟨(14337/1600), [(3,1), (16,9), (9,4), (12,6), (5,2), (17,10), (7,3), (18,11), (19,12), (2,1), (21,14), (20,13), (13,7), (10,5), (4,2), (1,1), (8,4), (14,8), (6,3), (11,6), (15,9)]⟩,
  ⟨(3151/320), [(7,3), (5,2), (13,7), (10,5), (2,1), (14,8), (8,4), (4,2), (15,9), (6,3), (11,6), (1,1), (16,10), (17,11), (21,15), (18,12), (12,7), (20,14), (19,13), (9,5), (3,2)]⟩,
  ⟨(17097/1600), [(10,5), (15,9), (16,10), (21,15), (2,1), (8,4), (11,6), (17,11), (20,14), (18,12), (19,13), (4,2), (6,3), (12,7), (1,1), (9,5), (13,8), (3,2), (7,4), (5,3), (14,9)]⟩,
  ⟨(7261/640), [(19,13), (18,12), (11,6), (8,4), (2,1), (6,3), (12,7), (4,2), (9,5), (13,8), (1,1), (14,9), (7,4), (10,6), (3,2), (15,10), (21,16), (5,3), (16,11), (20,15), (17,12)]⟩,
  ⟨(3931/320), [(12,7), (6,3), (2,1), (13,8), (4,2), (9,5), (21,16), (14,9), (20,15), (15,10), (19,14), (16,11), (10,6), (18,13), (17,12), (7,4), (1,1), (5,3), (3,2), (11,7), (8,5)]⟩,
  ⟨(20997/1600), [(6,3), (9,5), (15,10), (18,13), (16,11), (17,12), (2,1), (4,2), (10,6), (7,4), (11,7), (1,1), (5,3), (3,2), (12,8), (8,5), (21,17), (13,9), (20,16), (14,10), (19,15)]⟩,
  ⟨(13177/960), [(4,2), (2,1), (10,6), (7,4), (11,7), (21,17), (12,8), (5,3), (1,1), (20,16), (8,5), (3,2), (13,9), (19,15), (14,10), (18,14), (15,11), (17,13), (16,12), (9,6), (6,4)]⟩,
  ⟨(77931/5440), [(21,17), (4,2), (2,1), (11,7), (7,4), (20,16), (12,8), (19,15), (13,9), (5,3), (18,14), (8,5), (14,10), (17,13), (15,11), (16,12), (1,1), (3,2), (9,6), (6,4), (10,7)]⟩,
  ⟨(14347/960), [(12,8), (18,14), (2,1), (13,9), (17,13), (14,10), (16,12), (15,11), (8,5), (5,3), (3,2), (9,6), (21,18), (1,1), (6,4), (10,7), (20,17), (11,8), (19,16), (4,3), (7,5)]⟩,
  ⟨(84561/5440), [(2,1), (8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (1,1), (10,7), (6,4), (19,16), (11,8), (18,15), (12,9), (4,3), (17,14), (7,5), (13,10), (16,13), (14,11), (15,12)]⟩,
  ⟨(15517/960), [(5,3), (9,6), (19,16), (10,7), (18,15), (3,2), (6,4), (11,8), (17,14), (1,1), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3), (2,2), (8,6), (20,18)]⟩
]
private theorem ramseyMidpoint25Paths1_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (15517/960) (⟨0, by decide⟩ : Fin 22) (12007/1600)
      ramseyMidpoint25Paths1 = true := by decide +kernel

private def ramseyMidpoint25Paths2 : List (RamseyCell 22) := [
  ⟨(91191/5440), [(9,6), (5,3), (18,15), (10,7), (17,14), (11,8), (16,13), (3,2), (6,4), (12,9), (15,12), (13,10), (21,19), (14,11), (1,1), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2)]⟩,
  ⟨(27657/1600), [(11,8), (15,12), (12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (1,1), (7,5), (19,17), (4,3), (8,6), (18,16), (9,7), (17,15), (2,2), (5,4), (10,8), (21,20), (16,14)]⟩,
  ⟨(97821/5440), [(6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (8,6), (4,3), (17,15), (21,20), (9,7), (16,14), (10,8), (15,13), (2,2), (5,4), (11,9), (14,12), (12,10), (20,19), (13,11)]⟩,
  ⟨(29607/1600), [(6,4), (18,16), (3,2), (7,5), (21,20), (17,15), (8,6), (16,14), (1,1), (4,3), (9,7), (15,13), (20,19), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2)]⟩,
  ⟨(42363/2240), [(21,20), (17,15), (3,2), (7,5), (16,14), (8,6), (1,1), (20,19), (15,13), (4,3), (9,7), (14,12), (10,8), (13,11), (11,9), (12,10), (19,18), (5,4), (2,2), (18,17), (6,5)]⟩,
  ⟨(42561/2240), [(7,5), (3,2), (16,14), (20,19), (8,6), (15,13), (9,7), (14,12), (1,1), (4,3), (10,8), (13,11), (11,9), (19,18), (12,10), (5,4), (18,17), (2,2), (21,21), (6,5), (17,16)]⟩,
  ⟨(117831/6080), [(16,14), (7,5), (20,19), (3,2), (15,13), (8,6), (14,12), (9,7), (13,11), (10,8), (19,18), (4,3), (1,1), (12,10), (11,9), (18,17), (5,4), (21,21), (2,2), (17,16), (6,5)]⟩,
  ⟨(50403/2560), [(3,2), (8,6), (14,12), (19,18), (9,7), (13,11), (10,8), (12,10), (11,9), (4,3), (1,1), (18,17), (21,21), (5,4), (17,16), (2,2), (6,5), (20,20), (16,15), (7,6), (15,14)]⟩,
  ⟨(109611/5440), [(8,6), (3,2), (13,11), (9,7), (12,10), (10,8), (11,9), (18,17), (21,21), (4,3), (1,1), (17,16), (5,4), (20,20), (16,15), (2,2), (6,5), (15,14), (7,6), (19,19), (14,13)]⟩,
  ⟨(45291/2240), [(3,2), (9,7), (12,10), (18,17), (10,8), (21,21), (11,9), (4,3), (17,16), (1,1), (20,20), (5,4), (16,15), (6,5), (2,2), (15,14), (19,19), (7,6), (14,13), (8,7), (13,12)]⟩,
  ⟨(125241/6080), [(10,8), (17,16), (4,3), (20,20), (1,1), (16,15), (5,4), (15,14), (6,5), (19,19), (2,2), (14,13), (7,6), (13,12), (8,7), (21,22), (18,18), (12,11), (9,8), (3,3), (11,10)]⟩,
  ⟨(53523/2560), [(17,16), (20,20), (4,3), (16,15), (1,1), (5,4), (19,19), (15,14), (6,5), (14,13), (2,2), (7,6), (21,22), (13,12), (18,18), (8,7), (12,11), (9,8), (11,10), (10,9), (3,3)]⟩
]
private theorem ramseyMidpoint25Paths2_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (53523/2560) (⟨0, by decide⟩ : Fin 22) (15517/960)
      ramseyMidpoint25Paths2 = true := by decide +kernel

private def ramseyMidpoint25Paths3 : List (RamseyCell 22) := [
  ⟨(116241/5440), [(16,15), (4,3), (19,19), (15,14), (1,1), (5,4), (14,13), (6,5), (21,22), (18,18), (13,12), (7,6), (2,2), (12,11), (8,7), (11,10), (9,8), (10,9), (17,17), (20,21), (3,3)]⟩,
  ⟨(48021/2240), [(19,19), (4,3), (15,14), (21,22), (5,4), (1,1), (14,13), (18,18), (6,5), (13,12), (7,6), (12,11), (2,2), (8,7), (11,10), (17,17), (9,8), (20,21), (10,9), (3,3), (16,16)]⟩,
  ⟨(132651/6080), [(15,14), (4,3), (21,22), (14,13), (5,4), (18,18), (1,1), (13,12), (6,5), (12,11), (7,6), (11,10), (8,7), (17,17), (2,2), (20,21), (10,9), (9,8), (16,16), (3,3), (19,20)]⟩,
  ⟨(14343/640), [(14,13), (4,3), (13,12), (5,4), (20,21), (17,17), (1,1), (12,11), (6,5), (11,10), (7,6), (10,9), (8,7), (9,8), (16,16), (2,2), (19,20), (15,15), (3,3), (21,23), (18,19)]⟩,
  ⟨(138951/6080), [(13,12), (17,17), (5,4), (12,11), (6,5), (11,10), (1,1), (7,6), (10,9), (16,16), (8,7), (9,8), (19,20), (21,23), (2,2), (15,15), (18,19), (3,3), (14,14), (20,22), (4,4)]⟩,
  ⟨(59763/2560), [(5,4), (16,16), (11,10), (21,23), (6,5), (10,9), (7,6), (9,8), (8,7), (1,1), (15,15), (18,19), (2,2), (14,14), (20,22), (17,18), (3,3), (13,13), (4,4), (12,12), (19,21)]⟩,
  ⟨(146361/6080), [(6,5), (9,8), (15,15), (7,6), (8,7), (18,19), (20,22), (1,1), (14,14), (17,18), (2,2), (13,13), (19,21), (3,3), (12,12), (21,24), (16,17), (4,4), (11,11), (5,5), (10,10)]⟩,
  ⟨(62883/2560), [(14,14), (17,18), (1,1), (13,13), (19,21), (21,24), (2,2), (16,17), (12,12), (3,3), (11,11), (4,4), (18,20), (10,10), (15,16), (5,5), (9,9), (6,6), (20,23), (8,8), (7,7)]⟩,
  ⟨(56617/2240), [(13,13), (16,17), (1,1), (12,12), (18,20), (2,2), (11,11), (20,23), (15,16), (3,3), (10,10), (4,4), (9,9), (5,5), (8,8), (14,15), (6,6), (7,7), (17,19), (19,22), (21,25)]⟩,
  ⟨(66003/2560), [(12,12), (18,20), (20,23), (1,1), (15,16), (11,11), (2,2), (10,10), (3,3), (17,19), (9,9), (14,15), (4,4), (8,8), (21,25), (5,5), (19,22), (7,7), (6,6), (13,14), (16,18)]⟩,
  ⟨(42303/1600), [(11,11), (1,1), (17,19), (10,10), (21,25), (14,15), (19,22), (2,2), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (13,14), (16,18), (18,21), (20,24), (12,13), (15,17)]⟩,
  ⟨(26047/960), [(10,10), (1,1), (9,9), (16,18), (2,2), (13,14), (8,8), (20,24), (18,21), (3,3), (7,7), (4,4), (6,6), (5,5), (12,13), (15,17), (21,26), (11,12), (17,20), (19,23), (14,16)]⟩
]
private theorem ramseyMidpoint25Paths3_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (26047/960) (⟨0, by decide⟩ : Fin 22) (53523/2560)
      ramseyMidpoint25Paths3 = true := by decide +kernel

private def ramseyMidpoint25Paths4 : List (RamseyCell 22) := [
  ⟨(71283/2560), [(20,24), (9,9), (18,21), (13,14), (1,1), (8,8), (2,2), (7,7), (3,3), (6,6), (12,13), (4,4), (5,5), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16), (10,11), (16,19)]⟩,
  ⟨(118971/4160), [(12,13), (17,20), (7,7), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (14,16), (20,25), (16,19), (18,22), (10,11), (13,15), (9,10), (21,27), (8,9), (15,18), (19,24)]⟩,
  ⟨(9411/320), [(6,6), (1,1), (20,25), (14,16), (11,12), (5,5), (2,2), (4,4), (3,3), (18,22), (16,19), (10,11), (21,27), (13,15), (9,10), (19,24), (15,18), (17,21), (8,9), (12,14), (7,8)]⟩,
  ⟨(48397/1600), [(5,5), (1,1), (4,4), (2,2), (3,3), (10,11), (13,15), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (14,17), (7,8), (18,23), (16,20), (11,13), (21,28), (6,7)]⟩,
  ⟨(69123/2240), [(4,4), (17,21), (15,18), (1,1), (3,3), (2,2), (9,10), (20,26), (12,14), (8,9), (18,23), (14,17), (21,28), (16,20), (11,13), (7,8), (6,7), (19,25), (13,16), (5,6), (10,12)]⟩,
  ⟨(50347/1600), [(3,3), (1,1), (2,2), (9,10), (12,14), (18,23), (21,28), (14,17), (16,20), (8,9), (11,13), (19,25), (7,8), (13,16), (6,7), (17,22), (15,19), (10,12), (20,27), (5,6), (4,5)]⟩,
  ⟨(196011/6080), [(1,1), (8,9), (11,13), (17,22), (20,27), (13,16), (7,8), (15,19), (10,12), (6,7), (21,29), (18,24), (5,6), (12,15), (9,11), (16,21), (4,5), (14,18), (3,4), (2,3), (19,26)]⟩,
  ⟨(73863/2240), [(15,19), (13,16), (21,29), (7,8), (18,24), (10,12), (6,7), (16,21), (12,15), (14,18), (5,6), (19,26), (9,11), (4,5), (3,4), (17,23), (11,14), (20,28), (8,10), (2,3), (1,2)]⟩,
  ⟨33, [(21,29), (18,24), (7,8), (10,12), (6,7), (16,21), (12,15), (19,26), (14,18), (9,11), (5,6), (4,5), (20,28), (17,23), (11,14), (3,4), (8,10), (2,3), (15,20), (13,17), (1,2)]⟩
]
private theorem ramseyMidpoint25Paths4_checked :
    ramseyCellCheck 33 (39/64) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (26047/960)
      ramseyMidpoint25Paths4 = true := by decide +kernel

private def ramseyMidpoint25Join0 := ramseyMidpoint25Paths0 ++ ramseyMidpoint25Paths1
private theorem ramseyMidpoint25Join0_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (15517/960) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Join0 = true := ramseyCellCheck_append ramseyMidpoint25Paths0_checked ramseyMidpoint25Paths1_checked

private def ramseyMidpoint25Join1 := ramseyMidpoint25Paths2 ++ ramseyMidpoint25Paths3
private theorem ramseyMidpoint25Join1_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (26047/960) (⟨0, by decide⟩ : Fin 22) (15517/960)
      ramseyMidpoint25Join1 = true := ramseyCellCheck_append ramseyMidpoint25Paths2_checked ramseyMidpoint25Paths3_checked

private def ramseyMidpoint25Join2 := ramseyMidpoint25Join0 ++ ramseyMidpoint25Join1
private theorem ramseyMidpoint25Join2_checked :
    ramseyCellCheck 33 (39/64) (1203/160) (26047/960) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Join2 = true := ramseyCellCheck_append ramseyMidpoint25Join0_checked ramseyMidpoint25Join1_checked

private def ramseyMidpoint25Join3 := ramseyMidpoint25Join2 ++ ramseyMidpoint25Paths4
private theorem ramseyMidpoint25Join3_checked :
    ramseyCellCheck 33 (39/64) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint25Join3 = true := ramseyCellCheck_append ramseyMidpoint25Join2_checked ramseyMidpoint25Paths4_checked

private theorem ramseyMidpoint25 : ramseyMaxGap 33 22 (39/64) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint25Join3_checked
  have h := ramseyBound_of_numericCover 33 (39/64) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab25 :
    ∀ u ∈ Set.Icc ((121/200) : ℝ) (491/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (121/200) (491/800)
  convert ramseyMidpoint25 using 1 <;> norm_num

private def ramseyMidpoint26Paths0 : List (RamseyCell 22) := [
  ⟨(1153/1600), [(7,1), (10,2), (16,5), (19,7), (12,3), (14,4), (6,1), (20,8), (9,2), (17,6), (5,1), (21,9), (11,3), (4,1), (15,5), (13,4), (8,2), (18,7), (3,1), (2,1), (1,1)]⟩,
  ⟨(2259/1600), [(17,6), (21,9), (6,1), (9,2), (15,5), (5,1), (18,7), (11,3), (13,4), (8,2), (4,1), (19,8), (16,6), (3,1), (10,3), (2,1), (7,2), (14,5), (20,9), (12,4), (1,1)]⟩,
  ⟨(27327/12800), [(6,1), (13,4), (11,3), (19,8), (5,1), (16,6), (8,2), (20,9), (4,1), (14,5), (10,3), (21,10), (12,4), (3,1), (17,7), (7,2), (2,1), (1,1), (18,8), (15,6), (9,3)]⟩,
  ⟨(4237/1600), [(16,6), (20,9), (5,1), (8,2), (21,10), (14,5), (4,1), (17,7), (10,3), (12,4), (7,2), (3,1), (18,8), (15,6), (2,1), (9,3), (1,1), (6,2), (13,5), (19,9), (11,4)]⟩,
  ⟨(10487/3200), [(17,7), (5,1), (14,5), (8,2), (12,4), (10,3), (18,8), (4,1), (15,6), (7,2), (19,9), (3,1), (13,5), (9,3), (20,10), (2,1), (11,4), (16,7), (6,2), (21,11), (1,1)]⟩,
  ⟨(1243/320), [(5,1), (12,4), (18,8), (10,3), (15,6), (19,9), (4,1), (7,2), (20,10), (13,5), (3,1), (16,7), (9,3), (21,11), (11,4), (6,2), (2,1), (17,8), (14,6), (1,1), (8,3)]⟩,
  ⟨(23941/5440), [(20,10), (21,11), (4,1), (7,2), (13,5), (16,7), (9,3), (11,4), (3,1), (17,8), (6,2), (14,6), (2,1), (18,9), (8,3), (1,1), (12,5), (10,4), (5,2), (19,10), (15,7)]⟩,
  ⟨(64303/12800), [(7,2), (4,1), (11,4), (17,8), (9,3), (14,6), (18,9), (3,1), (6,2), (19,10), (12,5), (2,1), (15,7), (8,3), (20,11), (10,4), (21,12), (5,2), (1,1), (16,8), (13,6)]⟩,
  ⟨(100371/17600), [(18,9), (9,3), (4,1), (14,6), (19,10), (20,11), (21,12), (3,1), (6,2), (15,7), (12,5), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3), (11,5)]⟩,
  ⟨(34501/5440), [(15,7), (12,5), (6,2), (3,1), (10,4), (16,8), (8,3), (13,6), (17,9), (2,1), (5,2), (18,10), (11,5), (1,1), (14,7), (7,3), (19,11), (9,4), (20,12), (21,13), (4,2)]⟩,
  ⟨(90623/12800), [(10,4), (6,2), (17,9), (8,3), (13,6), (3,1), (18,10), (19,11), (20,12), (14,7), (2,1), (11,5), (21,13), (5,2), (9,4), (7,3), (15,8), (1,1), (12,6), (4,2), (16,9)]⟩,
  ⟨(101199/12800), [(3,1), (14,7), (11,5), (15,8), (5,2), (9,4), (2,1), (7,3), (16,9), (12,6), (17,10), (1,1), (4,2), (18,11), (10,5), (13,7), (19,12), (6,3), (20,13), (21,14), (8,4)]⟩
]
private theorem ramseyMidpoint26Paths0_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (101199/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Paths0 = true := by decide +kernel

private def ramseyMidpoint26Paths1 : List (RamseyCell 22) := [
  ⟨(93893/11200), [(11,5), (3,1), (15,8), (9,4), (5,2), (16,9), (7,3), (12,6), (2,1), (17,10), (18,11), (19,12), (21,14), (13,7), (1,1), (20,13), (10,5), (4,2), (8,4), (6,3), (14,8)]⟩,
  ⟨(585/64), [(3,1), (17,10), (9,4), (12,6), (18,11), (21,14), (5,2), (19,12), (20,13), (7,3), (2,1), (13,7), (10,5), (14,8), (4,2), (8,4), (1,1), (6,3), (15,9), (11,6), (16,10)]⟩,
  ⟨(15669/1600), [(7,3), (5,2), (13,7), (10,5), (2,1), (14,8), (15,9), (8,4), (4,2), (11,6), (6,3), (16,10), (1,1), (17,11), (21,15), (18,12), (20,14), (19,13), (12,7), (9,5), (3,2)]⟩,
  ⟨(117709/11200), [(10,5), (15,9), (21,15), (16,10), (20,14), (17,11), (11,6), (19,13), (2,1), (8,4), (18,12), (4,2), (6,3), (12,7), (1,1), (9,5), (13,8), (3,2), (7,4), (14,9), (5,3)]⟩,
  ⟨(35913/3200), [(17,11), (18,12), (11,6), (8,4), (2,1), (6,3), (12,7), (4,2), (9,5), (13,8), (1,1), (14,9), (7,4), (10,6), (21,16), (3,2), (15,10), (5,3), (20,15), (16,11), (19,14)]⟩,
  ⟨(19403/1600), [(12,7), (6,3), (2,1), (13,8), (4,2), (9,5), (21,16), (14,9), (20,15), (15,10), (19,14), (16,11), (10,6), (18,13), (17,12), (7,4), (1,1), (5,3), (3,2), (11,7), (8,5)]⟩,
  ⟨(20731/1600), [(6,3), (9,5), (15,10), (18,13), (16,11), (17,12), (2,1), (4,2), (10,6), (7,4), (11,7), (1,1), (5,3), (3,2), (12,8), (21,17), (8,5), (13,9), (20,16), (14,10), (19,15)]⟩,
  ⟨(64499/4800), [(4,2), (2,1), (10,6), (7,4), (11,7), (21,17), (12,8), (20,16), (5,3), (1,1), (8,5), (3,2), (13,9), (19,15), (14,10), (18,14), (15,11), (17,13), (16,12), (9,6), (6,4)]⟩,
  ⟨(76741/5440), [(21,17), (4,2), (2,1), (11,7), (7,4), (20,16), (12,8), (19,15), (13,9), (5,3), (18,14), (8,5), (14,10), (17,13), (15,11), (1,1), (16,12), (3,2), (9,6), (6,4), (10,7)]⟩,
  ⟨(70433/4800), [(7,4), (12,8), (18,14), (2,1), (13,9), (17,13), (14,10), (16,12), (15,11), (8,5), (5,3), (3,2), (9,6), (21,18), (1,1), (6,4), (10,7), (20,17), (11,8), (19,16), (4,3)]⟩,
  ⟨(196303/12800), [(2,1), (8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (1,1), (10,7), (6,4), (19,16), (11,8), (18,15), (12,9), (4,3), (17,14), (7,5), (13,10), (16,13), (14,11), (15,12)]⟩,
  ⟨(76367/4800), [(5,3), (9,6), (19,16), (10,7), (18,15), (3,2), (6,4), (11,8), (17,14), (1,1), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3), (2,2), (8,6), (20,18)]⟩
]
private theorem ramseyMidpoint26Paths1_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (76367/4800) (⟨0, by decide⟩ : Fin 22) (101199/12800)
      ramseyMidpoint26Paths1 = true := by decide +kernel

private def ramseyMidpoint26Paths2 : List (RamseyCell 22) := [
  ⟨(212127/12800), [(9,6), (5,3), (18,15), (10,7), (17,14), (11,8), (3,2), (16,13), (6,4), (12,9), (15,12), (21,19), (13,10), (14,11), (1,1), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2)]⟩,
  ⟨(5467/320), [(10,7), (16,13), (11,8), (15,12), (12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (1,1), (7,5), (19,17), (4,3), (8,6), (18,16), (9,7), (17,15), (2,2), (5,4), (21,20)]⟩,
  ⟨(227951/12800), [(6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (8,6), (4,3), (17,15), (21,20), (9,7), (16,14), (10,8), (2,2), (15,13), (5,4), (11,9), (14,12), (20,19), (12,10), (13,11)]⟩,
  ⟨(29313/1600), [(6,4), (18,16), (3,2), (21,20), (7,5), (17,15), (8,6), (1,1), (16,14), (4,3), (20,19), (9,7), (15,13), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2)]⟩,
  ⟨(211139/11200), [(17,15), (7,5), (3,2), (16,14), (20,19), (8,6), (15,13), (9,7), (1,1), (4,3), (14,12), (10,8), (13,11), (11,9), (19,18), (12,10), (5,4), (2,2), (18,17), (21,21), (6,5)]⟩,
  ⟨(583037/30400), [(16,14), (7,5), (20,19), (3,2), (15,13), (8,6), (14,12), (9,7), (1,1), (19,18), (4,3), (13,11), (10,8), (12,10), (11,9), (18,17), (5,4), (21,21), (2,2), (17,16), (6,5)]⟩,
  ⟨(249103/12800), [(15,13), (3,2), (8,6), (19,18), (14,12), (9,7), (13,11), (10,8), (12,10), (11,9), (4,3), (1,1), (18,17), (21,21), (5,4), (17,16), (2,2), (6,5), (20,20), (16,15), (7,6)]⟩,
  ⟨(108421/5440), [(8,6), (3,2), (13,11), (9,7), (12,10), (10,8), (11,9), (18,17), (21,21), (4,3), (1,1), (17,16), (5,4), (20,20), (16,15), (2,2), (6,5), (15,14), (7,6), (19,19), (14,13)]⟩,
  ⟨(44997/2240), [(3,2), (9,7), (12,10), (18,17), (21,21), (10,8), (11,9), (4,3), (17,16), (1,1), (20,20), (5,4), (16,15), (6,5), (2,2), (15,14), (19,19), (7,6), (14,13), (8,7), (13,12)]⟩,
  ⟨(620619/30400), [(3,2), (11,9), (10,8), (17,16), (4,3), (20,20), (1,1), (16,15), (5,4), (15,14), (19,19), (6,5), (2,2), (14,13), (7,6), (13,12), (8,7), (21,22), (18,18), (12,11), (9,8)]⟩,
  ⟨(264927/12800), [(17,16), (20,20), (4,3), (1,1), (16,15), (5,4), (19,19), (15,14), (6,5), (2,2), (14,13), (7,6), (21,22), (13,12), (18,18), (8,7), (12,11), (9,8), (11,10), (3,3), (10,9)]⟩,
  ⟨(575731/27200), [(16,15), (4,3), (19,19), (15,14), (1,1), (5,4), (14,13), (21,22), (6,5), (18,18), (13,12), (2,2), (7,6), (12,11), (8,7), (11,10), (9,8), (10,9), (17,17), (20,21), (3,3)]⟩
]
private theorem ramseyMidpoint26Paths2_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (575731/27200) (⟨0, by decide⟩ : Fin 22) (76367/4800)
      ramseyMidpoint26Paths2 = true := by decide +kernel

private def ramseyMidpoint26Paths3 : List (RamseyCell 22) := [
  ⟨(238831/11200), [(19,19), (4,3), (15,14), (21,22), (5,4), (1,1), (14,13), (18,18), (6,5), (13,12), (7,6), (12,11), (2,2), (8,7), (11,10), (17,17), (9,8), (20,21), (10,9), (3,3), (16,16)]⟩,
  ⟨(118981/5440), [(15,14), (21,22), (4,3), (14,13), (18,18), (5,4), (1,1), (13,12), (6,5), (12,11), (20,21), (7,6), (17,17), (11,10), (8,7), (10,9), (2,2), (9,8), (16,16), (19,20), (3,3)]⟩,
  ⟨(609357/27200), [(4,3), (13,12), (20,21), (5,4), (17,17), (12,11), (1,1), (6,5), (11,10), (7,6), (10,9), (8,7), (9,8), (16,16), (19,20), (2,2), (21,23), (15,15), (3,3), (18,19), (14,14)]⟩,
  ⟨(36801/1600), [(12,11), (5,4), (11,10), (6,5), (19,20), (16,16), (10,9), (7,6), (1,1), (9,8), (8,7), (21,23), (15,15), (2,2), (18,19), (14,14), (3,3), (20,22), (13,13), (17,18), (4,4)]⟩,
  ⟨(301823/12800), [(11,10), (21,23), (5,4), (10,9), (6,5), (9,8), (7,6), (8,7), (15,15), (1,1), (18,19), (20,22), (14,14), (2,2), (17,18), (13,13), (3,3), (12,12), (4,4), (19,21), (16,17)]⟩,
  ⟨(38779/1600), [(6,5), (8,7), (7,6), (20,22), (14,14), (1,1), (17,18), (13,13), (2,2), (19,21), (21,24), (12,12), (3,3), (16,17), (11,11), (4,4), (10,10), (5,5), (18,20), (15,16), (9,9)]⟩,
  ⟨(278693/11200), [(17,18), (19,21), (21,24), (13,13), (1,1), (16,17), (12,12), (2,2), (11,11), (3,3), (18,20), (15,16), (20,23), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (7,7), (14,15)]⟩,
  ⟨(40757/1600), [(16,17), (12,12), (1,1), (18,20), (20,23), (11,11), (2,2), (15,16), (10,10), (3,3), (9,9), (4,4), (17,19), (14,15), (8,8), (5,5), (7,7), (6,6), (21,25), (19,22), (13,14)]⟩,
  ⟨(83869/3200), [(15,16), (11,11), (1,1), (10,10), (2,2), (17,19), (21,25), (14,15), (19,22), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (13,14), (16,18), (18,21), (20,24), (12,13)]⟩,
  ⟨(129773/4800), [(10,10), (1,1), (9,9), (16,18), (2,2), (13,14), (20,24), (8,8), (18,21), (3,3), (7,7), (4,4), (6,6), (5,5), (12,13), (15,17), (21,26), (17,20), (11,12), (19,23), (14,16)]⟩,
  ⟨(354623/12800), [(20,24), (9,9), (18,21), (13,14), (1,1), (8,8), (2,2), (7,7), (3,3), (6,6), (12,13), (4,4), (5,5), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16), (10,11), (16,19)]⟩,
  ⟨(589577/20800), [(15,17), (19,23), (12,13), (7,7), (1,1), (17,20), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (14,16), (20,25), (16,19), (10,11), (18,22), (13,15), (9,10), (21,27), (8,9)]⟩
]
private theorem ramseyMidpoint26Paths3_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (589577/20800) (⟨0, by decide⟩ : Fin 22) (575731/27200)
      ramseyMidpoint26Paths3 = true := by decide +kernel

private def ramseyMidpoint26Paths4 : List (RamseyCell 22) := [
  ⟨(46691/1600), [(6,6), (1,1), (20,25), (14,16), (11,12), (5,5), (2,2), (4,4), (3,3), (18,22), (16,19), (10,11), (21,27), (13,15), (9,10), (19,24), (15,18), (17,21), (8,9), (12,14), (7,8)]⟩,
  ⟨(48019/1600), [(5,5), (1,1), (4,4), (2,2), (3,3), (10,11), (13,15), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (14,17), (7,8), (18,23), (16,20), (11,13), (21,28), (6,7)]⟩,
  ⟨(98401/3200), [(17,21), (4,4), (1,1), (15,18), (3,3), (2,2), (20,26), (9,10), (12,14), (18,23), (8,9), (14,17), (21,28), (16,20), (11,13), (7,8), (6,7), (19,25), (13,16), (5,6), (10,12)]⟩,
  ⟨(49997/1600), [(3,3), (1,1), (2,2), (9,10), (12,14), (18,23), (21,28), (14,17), (16,20), (8,9), (11,13), (19,25), (7,8), (13,16), (6,7), (17,22), (15,19), (10,12), (20,27), (5,6), (4,5)]⟩,
  ⟨(666719/20800), [(2,2), (19,25), (1,1), (8,9), (11,13), (17,22), (20,27), (13,16), (7,8), (15,19), (10,12), (6,7), (21,29), (18,24), (5,6), (12,15), (9,11), (16,21), (4,5), (14,18), (3,4)]⟩,
  ⟨(366571/11200), [(1,1), (15,19), (13,16), (21,29), (7,8), (18,24), (10,12), (6,7), (16,21), (12,15), (5,6), (14,18), (19,26), (9,11), (4,5), (3,4), (2,3), (20,28), (8,10), (17,23), (11,14)]⟩,
  ⟨33, [(18,24), (7,8), (10,12), (16,21), (6,7), (12,15), (19,26), (14,18), (9,11), (5,6), (20,28), (4,5), (17,23), (11,14), (3,4), (8,10), (2,3), (15,20), (21,30), (13,17), (1,2)]⟩
]
private theorem ramseyMidpoint26Paths4_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (589577/20800)
      ramseyMidpoint26Paths4 = true := by decide +kernel

private def ramseyMidpoint26Join0 := ramseyMidpoint26Paths0 ++ ramseyMidpoint26Paths1
private theorem ramseyMidpoint26Join0_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (76367/4800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Join0 = true := ramseyCellCheck_append ramseyMidpoint26Paths0_checked ramseyMidpoint26Paths1_checked

private def ramseyMidpoint26Join1 := ramseyMidpoint26Paths2 ++ ramseyMidpoint26Paths3
private theorem ramseyMidpoint26Join1_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (589577/20800) (⟨0, by decide⟩ : Fin 22) (76367/4800)
      ramseyMidpoint26Join1 = true := ramseyCellCheck_append ramseyMidpoint26Paths2_checked ramseyMidpoint26Paths3_checked

private def ramseyMidpoint26Join2 := ramseyMidpoint26Join0 ++ ramseyMidpoint26Join1
private theorem ramseyMidpoint26Join2_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) (589577/20800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Join2 = true := ramseyCellCheck_append ramseyMidpoint26Join0_checked ramseyMidpoint26Join1_checked

private def ramseyMidpoint26Join3 := ramseyMidpoint26Join2 ++ ramseyMidpoint26Paths4
private theorem ramseyMidpoint26Join3_checked :
    ramseyCellCheck 33 (989/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint26Join3 = true := ramseyCellCheck_append ramseyMidpoint26Join2_checked ramseyMidpoint26Paths4_checked

private theorem ramseyMidpoint26 : ramseyMaxGap 33 22 (989/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint26Join3_checked
  have h := ramseyBound_of_numericCover 33 (989/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab26 :
    ∀ u ∈ Set.Icc ((491/800) : ℝ) (249/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (491/800) (249/400)
  convert ramseyMidpoint26 using 1 <;> norm_num

private def ramseyMidpoint27Paths0 : List (RamseyCell 22) := [
  ⟨(8591/12800), [(7,1), (10,2), (14,4), (12,3), (20,8), (6,1), (17,6), (9,2), (21,9), (5,1), (15,5), (11,3), (4,1), (13,4), (18,7), (8,2), (3,1), (2,1), (1,1), (19,8), (16,6)]⟩,
  ⟨(28289/20800), [(6,1), (9,2), (15,5), (18,7), (11,3), (5,1), (13,4), (8,2), (19,8), (4,1), (16,6), (3,1), (20,9), (10,3), (14,5), (7,2), (2,1), (12,4), (21,10), (1,1), (17,7)]⟩,
  ⟨(24639/12800), [(9,2), (6,1), (13,4), (11,3), (19,8), (5,1), (16,6), (8,2), (20,9), (4,1), (14,5), (21,10), (10,3), (12,4), (3,1), (17,7), (7,2), (2,1), (1,1), (18,8), (15,6)]⟩,
  ⟨(54367/20800), [(16,6), (21,10), (5,1), (8,2), (14,5), (17,7), (10,3), (4,1), (12,4), (7,2), (18,8), (3,1), (15,6), (2,1), (19,9), (9,3), (13,5), (6,2), (1,1), (11,4), (20,10)]⟩,
  ⟨(40687/12800), [(17,7), (14,5), (8,2), (5,1), (12,4), (10,3), (18,8), (4,1), (15,6), (7,2), (19,9), (3,1), (13,5), (20,10), (9,3), (16,7), (11,4), (2,1), (21,11), (6,2), (1,1)]⟩,
  ⟨(16089/4160), [(10,3), (19,9), (15,6), (20,10), (4,1), (7,2), (21,11), (13,5), (16,7), (9,3), (3,1), (11,4), (6,2), (17,8), (2,1), (14,6), (1,1), (18,9), (8,3), (12,5), (5,2)]⟩,
  ⟨(13883/3200), [(21,11), (16,7), (4,1), (13,5), (7,2), (11,4), (9,3), (17,8), (3,1), (14,6), (6,2), (18,9), (2,1), (12,5), (8,3), (19,10), (1,1), (10,4), (15,7), (5,2), (20,11)]⟩,
  ⟨(7899/1600), [(7,2), (4,1), (17,8), (11,4), (9,3), (14,6), (18,9), (3,1), (6,2), (19,10), (12,5), (20,11), (2,1), (15,7), (8,3), (21,12), (10,4), (5,2), (1,1), (16,8), (13,6)]⟩,
  ⟨(72783/12800), [(4,1), (19,10), (20,11), (21,12), (15,7), (12,5), (6,2), (3,1), (10,4), (8,3), (16,8), (2,1), (13,6), (5,2), (17,9), (1,1), (11,5), (18,10), (7,3), (9,4), (14,7)]⟩,
  ⟨(16627/2560), [(12,5), (16,8), (6,2), (10,4), (3,1), (8,3), (17,9), (13,6), (18,10), (2,1), (5,2), (19,11), (11,5), (14,7), (20,12), (21,13), (7,3), (1,1), (9,4), (4,2), (15,8)]⟩,
  ⟨(78479/11200), [(17,9), (10,4), (6,2), (13,6), (8,3), (18,10), (3,1), (19,11), (20,12), (21,13), (14,7), (11,5), (5,2), (2,1), (9,4), (7,3), (15,8), (1,1), (12,6), (16,9), (4,2)]⟩,
  ⟨(99183/12800), [(8,3), (3,1), (14,7), (11,5), (15,8), (5,2), (9,4), (2,1), (7,3), (16,9), (12,6), (17,10), (1,1), (4,2), (18,11), (10,5), (13,7), (19,12), (20,13), (21,14), (6,3)]⟩
]
private theorem ramseyMidpoint27Paths0_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (99183/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Paths0 = true := by decide +kernel

private def ramseyMidpoint27Paths1 : List (RamseyCell 22) := [
  ⟨(92521/11200), [(11,5), (3,1), (15,8), (16,9), (9,4), (5,2), (12,6), (7,3), (17,10), (2,1), (18,11), (19,12), (21,14), (20,13), (13,7), (10,5), (4,2), (1,1), (8,4), (6,3), (14,8)]⟩,
  ⟨(115231/12800), [(3,1), (17,10), (9,4), (12,6), (18,11), (21,14), (19,12), (20,13), (5,2), (7,3), (2,1), (13,7), (10,5), (14,8), (4,2), (8,4), (1,1), (6,3), (15,9), (11,6), (16,10)]⟩,
  ⟨(15431/1600), [(7,3), (5,2), (13,7), (10,5), (2,1), (14,8), (15,9), (8,4), (4,2), (11,6), (6,3), (16,10), (1,1), (17,11), (21,15), (18,12), (20,14), (19,13), (12,7), (9,5), (3,2)]⟩,
  ⟨(3367/320), [(10,5), (15,9), (21,15), (16,10), (20,14), (17,11), (19,13), (18,12), (2,1), (11,6), (8,4), (4,2), (6,3), (12,7), (1,1), (9,5), (13,8), (3,2), (7,4), (14,9), (5,3)]⟩,
  ⟨(35521/3200), [(18,12), (11,6), (8,4), (2,1), (6,3), (12,7), (4,2), (9,5), (13,8), (1,1), (14,9), (7,4), (21,16), (10,6), (3,2), (15,10), (5,3), (20,15), (16,11), (19,14), (17,12)]⟩,
  ⟨(18841/1600), [(8,4), (12,7), (2,1), (6,3), (13,8), (4,2), (9,5), (21,16), (14,9), (20,15), (15,10), (19,14), (16,11), (18,13), (17,12), (1,1), (10,6), (7,4), (3,2), (5,3), (11,7)]⟩,
  ⟨(79519/6400), [(12,7), (21,16), (13,8), (6,3), (2,1), (9,5), (4,2), (20,15), (14,9), (19,14), (15,10), (18,13), (16,11), (17,12), (10,6), (7,4), (1,1), (5,3), (3,2), (11,7), (8,5)]⟩,
  ⟨(63113/4800), [(4,2), (2,1), (10,6), (7,4), (11,7), (21,17), (12,8), (20,16), (5,3), (1,1), (8,5), (3,2), (13,9), (19,15), (14,10), (18,14), (15,11), (17,13), (16,12), (9,6), (6,4)]⟩,
  ⟨(30661/2240), [(4,2), (2,1), (10,6), (7,4), (21,17), (11,7), (20,16), (12,8), (5,3), (1,1), (8,5), (3,2), (19,15), (13,9), (18,14), (14,10), (17,13), (15,11), (16,12), (9,6), (6,4)]⟩,
  ⟨(23001/1600), [(7,4), (2,1), (12,8), (18,14), (13,9), (17,13), (14,10), (16,12), (15,11), (8,5), (5,3), (3,2), (1,1), (9,6), (21,18), (6,4), (10,7), (20,17), (11,8), (19,16), (4,3)]⟩,
  ⟨(167347/11200), [(16,12), (2,1), (14,10), (15,11), (8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (1,1), (6,4), (10,7), (19,16), (11,8), (18,15), (4,3), (12,9), (17,14), (7,5), (13,10)]⟩,
  ⟨(25007/1600), [(8,5), (20,17), (5,3), (9,6), (19,16), (10,7), (18,15), (3,2), (6,4), (1,1), (11,8), (17,14), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3), (2,2)]⟩
]
private theorem ramseyMidpoint27Paths1_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (25007/1600) (⟨0, by decide⟩ : Fin 22) (99183/12800)
      ramseyMidpoint27Paths1 = true := by decide +kernel

private def ramseyMidpoint27Paths2 : List (RamseyCell 22) := [
  ⟨(181389/11200), [(5,3), (9,6), (18,15), (10,7), (17,14), (3,2), (11,8), (16,13), (6,4), (12,9), (21,19), (15,12), (1,1), (13,10), (14,11), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2)]⟩,
  ⟨(509433/30400), [(5,3), (17,14), (10,7), (16,13), (21,19), (11,8), (15,12), (12,9), (14,11), (6,4), (3,2), (13,10), (20,18), (1,1), (7,5), (4,3), (19,17), (8,6), (18,16), (2,2), (9,7)]⟩,
  ⟨(195431/11200), [(12,9), (13,10), (6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (4,3), (8,6), (17,15), (21,20), (9,7), (16,14), (2,2), (10,8), (15,13), (5,4), (11,9), (20,19), (14,12)]⟩,
  ⟨(547547/30400), [(6,4), (3,2), (18,16), (7,5), (21,20), (17,15), (1,1), (8,6), (4,3), (16,14), (9,7), (15,13), (20,19), (10,8), (14,12), (11,9), (13,11), (5,4), (2,2), (12,10), (19,18)]⟩,
  ⟨(207111/11200), [(21,20), (17,15), (3,2), (7,5), (16,14), (20,19), (8,6), (1,1), (15,13), (4,3), (9,7), (14,12), (10,8), (13,11), (11,9), (12,10), (19,18), (5,4), (2,2), (18,17), (6,5)]⟩,
  ⟨(246191/12800), [(20,19), (16,14), (7,5), (3,2), (15,13), (8,6), (14,12), (19,18), (9,7), (13,11), (1,1), (10,8), (4,3), (12,10), (11,9), (18,17), (21,21), (5,4), (2,2), (17,16), (6,5)]⟩,
  ⟨(222837/11200), [(8,6), (3,2), (13,11), (9,7), (12,10), (10,8), (18,17), (21,21), (11,9), (4,3), (1,1), (17,16), (20,20), (5,4), (16,15), (2,2), (6,5), (15,14), (19,19), (7,6), (14,13)]⟩,
  ⟨(262239/12800), [(3,2), (10,8), (17,16), (20,20), (4,3), (1,1), (16,15), (5,4), (19,19), (15,14), (6,5), (2,2), (14,13), (7,6), (21,22), (13,12), (18,18), (8,7), (12,11), (9,8), (11,10)]⟩,
  ⟨(237557/11200), [(16,15), (19,19), (4,3), (15,14), (21,22), (1,1), (5,4), (14,13), (18,18), (6,5), (13,12), (7,6), (2,2), (12,11), (8,7), (11,10), (20,21), (17,17), (9,8), (10,9), (3,3)]⟩,
  ⟨(278287/12800), [(4,3), (18,18), (14,13), (5,4), (1,1), (13,12), (6,5), (20,21), (12,11), (17,17), (7,6), (11,10), (8,7), (10,9), (9,8), (2,2), (16,16), (19,20), (3,3), (15,15), (21,23)]⟩,
  ⟨(250921/11200), [(4,3), (20,21), (13,12), (17,17), (5,4), (12,11), (6,5), (1,1), (11,10), (7,6), (10,9), (8,7), (16,16), (19,20), (9,8), (2,2), (21,23), (15,15), (18,19), (3,3), (14,14)]⟩,
  ⟨(476767/20800), [(12,11), (5,4), (19,20), (11,10), (6,5), (16,16), (10,9), (1,1), (7,6), (21,23), (9,8), (8,7), (15,15), (2,2), (18,19), (14,14), (3,3), (20,22), (17,18), (13,13), (4,4)]⟩
]
private theorem ramseyMidpoint27Paths2_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (476767/20800) (⟨0, by decide⟩ : Fin 22) (25007/1600)
      ramseyMidpoint27Paths2 = true := by decide +kernel

private def ramseyMidpoint27Paths3 : List (RamseyCell 22) := [
  ⟨(265641/11200), [(10,9), (6,5), (9,8), (7,6), (15,15), (18,19), (8,7), (1,1), (20,22), (14,14), (17,18), (2,2), (13,13), (3,3), (19,21), (12,12), (21,24), (16,17), (4,4), (11,11), (5,5)]⟩,
  ⟨(4691/192), [(14,14), (17,18), (19,21), (21,24), (1,1), (13,13), (16,17), (2,2), (12,12), (3,3), (11,11), (18,20), (15,16), (20,23), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7)]⟩,
  ⟨(758747/30400), [(13,13), (16,17), (1,1), (12,12), (2,2), (18,20), (11,11), (20,23), (15,16), (3,3), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (14,15), (17,19), (7,7), (21,25), (19,22)]⟩,
  ⟨(123293/4800), [(12,12), (15,16), (1,1), (11,11), (2,2), (10,10), (17,19), (21,25), (14,15), (19,22), (3,3), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (13,14), (16,18), (18,21), (20,24)]⟩,
  ⟨(42077/1600), [(11,11), (21,25), (17,19), (1,1), (19,22), (10,10), (14,15), (2,2), (9,9), (3,3), (8,8), (4,4), (7,7), (16,18), (13,14), (5,5), (6,6), (20,24), (18,21), (12,13), (15,17)]⟩,
  ⟨(129311/4800), [(10,10), (1,1), (9,9), (16,18), (20,24), (13,14), (18,21), (2,2), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (12,13), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16)]⟩,
  ⟨(88321/3200), [(9,9), (13,14), (1,1), (8,8), (2,2), (7,7), (21,26), (15,17), (3,3), (12,13), (6,6), (4,4), (5,5), (19,23), (17,20), (11,12), (14,16), (10,11), (20,25), (16,19), (18,22)]⟩,
  ⟨(3657/128), [(15,17), (19,23), (12,13), (17,20), (7,7), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (14,16), (20,25), (16,19), (18,22), (10,11), (13,15), (21,27), (9,10), (8,9)]⟩,
  ⟨(93083/3200), [(14,16), (6,6), (1,1), (11,12), (5,5), (18,22), (2,2), (16,19), (4,4), (3,3), (21,27), (10,11), (13,15), (19,24), (9,10), (15,18), (17,21), (12,14), (8,9), (7,8), (20,26)]⟩,
  ⟨(47641/1600), [(5,5), (1,1), (4,4), (2,2), (3,3), (10,11), (13,15), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (14,17), (7,8), (18,23), (16,20), (11,13), (21,28), (6,7)]⟩,
  ⟨(339111/11200), [(13,15), (10,11), (4,4), (1,1), (3,3), (2,2), (17,21), (15,18), (20,26), (9,10), (12,14), (8,9), (18,23), (14,17), (21,28), (16,20), (7,8), (11,13), (6,7), (19,25), (5,6)]⟩,
  ⟨(49647/1600), [(3,3), (1,1), (2,2), (9,10), (12,14), (21,28), (18,23), (14,17), (16,20), (8,9), (11,13), (19,25), (7,8), (13,16), (6,7), (17,22), (15,19), (10,12), (20,27), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint27Paths3_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (49647/1600) (⟨0, by decide⟩ : Fin 22) (476767/20800)
      ramseyMidpoint27Paths3 = true := by decide +kernel

private def ramseyMidpoint27Paths4 : List (RamseyCell 22) := [
  ⟨(353153/11200), [(2,2), (1,1), (16,20), (14,17), (19,25), (8,9), (11,13), (7,8), (17,22), (13,16), (20,27), (15,19), (6,7), (10,12), (5,6), (21,29), (18,24), (4,5), (12,15), (9,11), (3,4)]⟩,
  ⟨(567607/17600), [(1,1), (8,9), (11,13), (20,27), (17,22), (13,16), (15,19), (7,8), (21,29), (10,12), (18,24), (6,7), (12,15), (5,6), (16,21), (14,18), (9,11), (19,26), (4,5), (3,4), (2,3)]⟩,
  ⟨(73439/2240), [(1,1), (15,19), (21,29), (13,16), (18,24), (7,8), (10,12), (6,7), (16,21), (12,15), (19,26), (14,18), (5,6), (9,11), (4,5), (20,28), (17,23), (3,4), (11,14), (8,10), (2,3)]⟩,
  ⟨33, [(7,8), (10,12), (16,21), (19,26), (12,15), (6,7), (14,18), (9,11), (5,6), (20,28), (17,23), (4,5), (11,14), (21,30), (8,10), (15,20), (3,4), (13,17), (2,3), (1,2), (18,25)]⟩
]
private theorem ramseyMidpoint27Paths4_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (49647/1600)
      ramseyMidpoint27Paths4 = true := by decide +kernel

private def ramseyMidpoint27Join0 := ramseyMidpoint27Paths0 ++ ramseyMidpoint27Paths1
private theorem ramseyMidpoint27Join0_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (25007/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Join0 = true := ramseyCellCheck_append ramseyMidpoint27Paths0_checked ramseyMidpoint27Paths1_checked

private def ramseyMidpoint27Join1 := ramseyMidpoint27Paths2 ++ ramseyMidpoint27Paths3
private theorem ramseyMidpoint27Join1_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (49647/1600) (⟨0, by decide⟩ : Fin 22) (25007/1600)
      ramseyMidpoint27Join1 = true := ramseyCellCheck_append ramseyMidpoint27Paths2_checked ramseyMidpoint27Paths3_checked

private def ramseyMidpoint27Join2 := ramseyMidpoint27Join0 ++ ramseyMidpoint27Join1
private theorem ramseyMidpoint27Join2_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (49647/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Join2 = true := ramseyCellCheck_append ramseyMidpoint27Join0_checked ramseyMidpoint27Join1_checked

private def ramseyMidpoint27Join3 := ramseyMidpoint27Join2 ++ ramseyMidpoint27Paths4
private theorem ramseyMidpoint27Join3_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Join3 = true := ramseyCellCheck_append ramseyMidpoint27Join2_checked ramseyMidpoint27Paths4_checked

private theorem ramseyMidpoint27 : ramseyMaxGap 33 22 (1003/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint27Join3_checked
  have h := ramseyBound_of_numericCover 33 (1003/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab27 :
    ∀ u ∈ Set.Icc ((249/400) : ℝ) (101/160), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (249/400) (101/160)
  convert ramseyMidpoint27 using 1 <;> norm_num

private def ramseyMidpoint28Paths0 : List (RamseyCell 22) := [
  ⟨(13101/22400), [(7,1), (14,4), (12,3), (20,8), (6,1), (17,6), (21,9), (9,2), (5,1), (15,5), (11,3), (18,7), (13,4), (4,1), (8,2), (3,1), (2,1), (19,8), (16,6), (1,1), (10,3)]⟩,
  ⟨(1667/1280), [(6,1), (9,2), (15,5), (18,7), (11,3), (5,1), (13,4), (19,8), (8,2), (4,1), (16,6), (20,9), (3,1), (10,3), (14,5), (7,2), (2,1), (12,4), (21,10), (1,1), (17,7)]⟩,
  ⟨(109309/54400), [(6,1), (13,4), (19,8), (11,3), (5,1), (16,6), (20,9), (8,2), (4,1), (21,10), (14,5), (10,3), (17,7), (12,4), (3,1), (7,2), (2,1), (18,8), (1,1), (15,6), (9,3)]⟩,
  ⟨(16443/6400), [(16,6), (21,10), (5,1), (8,2), (14,5), (17,7), (10,3), (4,1), (12,4), (18,8), (7,2), (3,1), (15,6), (19,9), (2,1), (9,3), (13,5), (6,2), (1,1), (11,4), (20,10)]⟩,
  ⟨(178227/54400), [(14,5), (8,2), (5,1), (12,4), (18,8), (10,3), (4,1), (15,6), (19,9), (7,2), (3,1), (20,10), (13,5), (9,3), (16,7), (21,11), (11,4), (2,1), (6,2), (1,1), (17,8)]⟩,
  ⟨(98431/25600), [(10,3), (19,9), (15,6), (20,10), (4,1), (21,11), (7,2), (13,5), (16,7), (9,3), (3,1), (11,4), (17,8), (6,2), (2,1), (14,6), (18,9), (1,1), (8,3), (12,5), (5,2)]⟩,
  ⟨(118799/25600), [(16,7), (13,5), (7,2), (4,1), (11,4), (17,8), (9,3), (3,1), (14,6), (18,9), (6,2), (2,1), (19,10), (12,5), (8,3), (15,7), (20,11), (10,4), (1,1), (21,12), (5,2)]⟩,
  ⟨(3439/640), [(11,4), (18,9), (9,3), (4,1), (14,6), (19,10), (20,11), (21,12), (3,1), (6,2), (15,7), (12,5), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3)]⟩,
  ⟨(398123/67200), [(4,1), (15,7), (12,5), (6,2), (3,1), (16,8), (10,4), (8,3), (13,6), (17,9), (2,1), (5,2), (18,10), (11,5), (1,1), (19,11), (14,7), (7,3), (9,4), (20,12), (21,13)]⟩,
  ⟨(21249/3200), [(16,8), (6,2), (10,4), (17,9), (3,1), (8,3), (13,6), (18,10), (19,11), (20,12), (2,1), (21,13), (5,2), (14,7), (11,5), (7,3), (9,4), (1,1), (15,8), (4,2), (12,6)]⟩,
  ⟨(208183/28800), [(6,2), (19,11), (8,3), (20,12), (21,13), (3,1), (14,7), (11,5), (5,2), (2,1), (15,8), (9,4), (7,3), (12,6), (16,9), (1,1), (4,2), (17,10), (10,5), (18,11), (13,7)]⟩,
  ⟨(25303/3200), [(14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (16,9), (7,3), (2,1), (12,6), (17,10), (18,11), (19,12), (21,14), (20,13), (1,1), (4,2), (13,7), (10,5), (6,3), (8,4)]⟩
]
private theorem ramseyMidpoint28Paths0_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (25303/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Paths0 = true := by decide +kernel

private def ramseyMidpoint28Paths1 : List (RamseyCell 22) := [
  ⟨(244669/28800), [(3,1), (16,9), (9,4), (17,10), (12,6), (5,2), (7,3), (18,11), (21,14), (19,12), (20,13), (2,1), (13,7), (10,5), (4,2), (1,1), (14,8), (8,4), (6,3), (11,6), (15,9)]⟩,
  ⟨(29357/3200), [(3,1), (12,6), (9,4), (5,2), (7,3), (13,7), (2,1), (10,5), (14,8), (4,2), (8,4), (15,9), (6,3), (1,1), (11,6), (16,10), (17,11), (21,15), (18,12), (20,14), (19,13)]⟩,
  ⟨(56231/5760), [(7,3), (5,2), (10,5), (14,8), (15,9), (2,1), (8,4), (16,10), (21,15), (11,6), (4,2), (17,11), (20,14), (6,3), (18,12), (19,13), (1,1), (12,7), (9,5), (3,2), (13,8)]⟩,
  ⟨(33411/3200), [(5,2), (10,5), (15,9), (21,15), (16,10), (20,14), (17,11), (19,13), (18,12), (2,1), (11,6), (8,4), (4,2), (6,3), (12,7), (1,1), (9,5), (13,8), (3,2), (7,4), (14,9)]⟩,
  ⟨(317641/28800), [(11,6), (8,4), (2,1), (12,7), (6,3), (4,2), (9,5), (13,8), (14,9), (1,1), (21,16), (7,4), (15,10), (20,15), (10,6), (3,2), (16,11), (19,14), (5,3), (17,12), (18,13)]⟩,
  ⟨(114157/9600), [(12,7), (6,3), (21,16), (2,1), (13,8), (4,2), (9,5), (20,15), (14,9), (19,14), (15,10), (18,13), (16,11), (17,12), (10,6), (7,4), (1,1), (5,3), (3,2), (11,7), (8,5)]⟩,
  ⟨(771483/60800), [(14,9), (6,3), (18,13), (9,5), (15,10), (17,12), (16,11), (2,1), (4,2), (10,6), (7,4), (11,7), (1,1), (5,3), (3,2), (21,17), (12,8), (8,5), (20,16), (13,9), (19,15)]⟩,
  ⟨(43219/3200), [(4,2), (2,1), (10,6), (7,4), (21,17), (11,7), (20,16), (12,8), (5,3), (1,1), (3,2), (8,5), (19,15), (13,9), (18,14), (14,10), (17,13), (15,11), (16,12), (9,6), (6,4)]⟩,
  ⟨(362431/25600), [(11,7), (19,15), (2,1), (7,4), (12,8), (18,14), (13,9), (17,13), (14,10), (16,12), (15,11), (8,5), (5,3), (3,2), (1,1), (9,6), (21,18), (6,4), (10,7), (20,17), (4,3)]⟩,
  ⟨(332083/22400), [(13,9), (16,12), (2,1), (14,10), (15,11), (8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (1,1), (6,4), (10,7), (19,16), (11,8), (18,15), (4,3), (12,9), (17,14), (7,5)]⟩,
  ⟨(394863/25600), [(2,1), (8,5), (20,17), (5,3), (9,6), (19,16), (3,2), (10,7), (18,15), (1,1), (6,4), (11,8), (17,14), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3)]⟩,
  ⟨(360461/22400), [(5,3), (9,6), (18,15), (10,7), (17,14), (3,2), (11,8), (6,4), (16,13), (1,1), (12,9), (21,19), (15,12), (13,10), (14,11), (7,5), (20,18), (4,3), (8,6), (2,2), (19,17)]⟩
]
private theorem ramseyMidpoint28Paths1_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (360461/22400) (⟨0, by decide⟩ : Fin 22) (25303/3200)
      ramseyMidpoint28Paths1 = true := by decide +kernel

private def ramseyMidpoint28Paths2 : List (RamseyCell 22) := [
  ⟨(85459/5120), [(5,3), (21,19), (10,7), (16,13), (11,8), (15,12), (12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (1,1), (7,5), (19,17), (4,3), (8,6), (18,16), (2,2), (9,7), (17,15)]⟩,
  ⟨(388839/22400), [(12,9), (13,10), (6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (4,3), (8,6), (17,15), (21,20), (9,7), (16,14), (2,2), (10,8), (15,13), (5,4), (20,19), (11,9), (14,12)]⟩,
  ⟨(1088283/60800), [(6,4), (18,16), (3,2), (7,5), (21,20), (17,15), (1,1), (8,6), (4,3), (16,14), (9,7), (20,19), (15,13), (10,8), (14,12), (11,9), (2,2), (13,11), (5,4), (12,10), (19,18)]⟩,
  ⟨(83007/4480), [(17,15), (3,2), (7,5), (16,14), (20,19), (8,6), (15,13), (1,1), (9,7), (4,3), (14,12), (10,8), (13,11), (19,18), (11,9), (12,10), (5,4), (2,2), (18,17), (21,21), (6,5)]⟩,
  ⟨(488399/25600), [(20,19), (16,14), (7,5), (3,2), (15,13), (8,6), (14,12), (19,18), (9,7), (1,1), (13,11), (4,3), (10,8), (12,10), (11,9), (18,17), (21,21), (5,4), (2,2), (17,16), (6,5)]⟩,
  ⟨(443413/22400), [(3,2), (8,6), (13,11), (9,7), (12,10), (21,21), (18,17), (10,8), (11,9), (4,3), (1,1), (17,16), (20,20), (5,4), (16,15), (2,2), (6,5), (15,14), (19,19), (7,6), (14,13)]⟩,
  ⟨(520831/25600), [(3,2), (11,9), (10,8), (17,16), (20,20), (4,3), (1,1), (16,15), (5,4), (19,19), (15,14), (6,5), (2,2), (14,13), (7,6), (21,22), (18,18), (13,12), (8,7), (12,11), (9,8)]⟩,
  ⟨(27011/1280), [(16,15), (19,19), (4,3), (15,14), (21,22), (1,1), (5,4), (14,13), (18,18), (6,5), (13,12), (7,6), (2,2), (12,11), (8,7), (20,21), (11,10), (17,17), (9,8), (10,9), (3,3)]⟩,
  ⟨(553263/25600), [(21,22), (15,14), (4,3), (18,18), (14,13), (5,4), (1,1), (13,12), (6,5), (20,21), (12,11), (17,17), (7,6), (11,10), (8,7), (2,2), (10,9), (9,8), (16,16), (19,20), (3,3)]⟩,
  ⟨(500169/22400), [(4,3), (20,21), (13,12), (17,17), (5,4), (12,11), (1,1), (6,5), (11,10), (7,6), (10,9), (19,20), (8,7), (16,16), (9,8), (2,2), (21,23), (15,15), (18,19), (3,3), (14,14)]⟩,
  ⟨(117139/5120), [(12,11), (5,4), (19,20), (11,10), (16,16), (6,5), (21,23), (10,9), (7,6), (1,1), (9,8), (8,7), (15,15), (18,19), (2,2), (20,22), (14,14), (3,3), (17,18), (13,13), (4,4)]⟩,
  ⟨(75651/3200), [(5,4), (10,9), (6,5), (9,8), (18,19), (7,6), (15,15), (8,7), (1,1), (20,22), (14,14), (17,18), (2,2), (13,13), (3,3), (19,21), (21,24), (12,12), (16,17), (4,4), (11,11)]⟩
]
private theorem ramseyMidpoint28Paths2_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (75651/3200) (⟨0, by decide⟩ : Fin 22) (360461/22400)
      ramseyMidpoint28Paths2 = true := by decide +kernel

private def ramseyMidpoint28Paths3 : List (RamseyCell 22) := [
  ⟨(140317/5760), [(14,14), (17,18), (19,21), (21,24), (1,1), (13,13), (16,17), (2,2), (12,12), (3,3), (11,11), (18,20), (15,16), (20,23), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7)]⟩,
  ⟨(1510683/60800), [(13,13), (16,17), (1,1), (12,12), (2,2), (18,20), (20,23), (11,11), (15,16), (3,3), (10,10), (4,4), (9,9), (5,5), (8,8), (17,19), (6,6), (14,15), (7,7), (21,25), (19,22)]⟩,
  ⟨(738071/28800), [(12,12), (15,16), (1,1), (11,11), (2,2), (10,10), (17,19), (21,25), (14,15), (19,22), (3,3), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (13,14), (16,18), (18,21), (20,24)]⟩,
  ⟨(504223/19200), [(11,11), (17,19), (19,22), (1,1), (10,10), (14,15), (2,2), (9,9), (3,3), (8,8), (16,18), (13,14), (4,4), (7,7), (20,24), (5,5), (6,6), (18,21), (12,13), (15,17), (21,26)]⟩,
  ⟨(605769/22400), [(10,10), (16,18), (1,1), (20,24), (9,9), (18,21), (13,14), (2,2), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (12,13), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16)]⟩,
  ⟨(264547/9600), [(13,14), (8,8), (1,1), (21,26), (7,7), (2,2), (15,17), (12,13), (6,6), (3,3), (19,23), (5,5), (4,4), (17,20), (11,12), (14,16), (20,25), (10,11), (16,19), (18,22), (9,10)]⟩,
  ⟨(109031/3840), [(19,23), (8,8), (17,20), (12,13), (1,1), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (11,12), (14,16), (20,25), (16,19), (18,22), (10,11), (13,15), (21,27), (9,10), (15,18)]⟩,
  ⟨(1214153/41600), [(14,16), (18,22), (6,6), (11,12), (1,1), (16,19), (5,5), (2,2), (4,4), (21,27), (3,3), (10,11), (13,15), (19,24), (15,18), (9,10), (17,21), (12,14), (8,9), (20,26), (7,8)]⟩,
  ⟨(288871/9600), [(5,5), (1,1), (4,4), (2,2), (3,3), (19,24), (10,11), (13,15), (17,21), (15,18), (9,10), (20,26), (12,14), (8,9), (18,23), (14,17), (7,8), (21,28), (16,20), (11,13), (6,7)]⟩,
  ⟨(296461/9600), [(4,4), (1,1), (3,3), (2,2), (9,10), (12,14), (21,28), (18,23), (14,17), (16,20), (8,9), (11,13), (19,25), (7,8), (6,7), (13,16), (17,22), (15,19), (10,12), (20,27), (5,6)]⟩,
  ⟨(703457/22400), [(3,3), (1,1), (2,2), (16,20), (14,17), (19,25), (8,9), (11,13), (7,8), (17,22), (20,27), (13,16), (15,19), (6,7), (10,12), (5,6), (21,29), (18,24), (4,5), (12,15), (9,11)]⟩,
  ⟨(1128823/35200), [(2,2), (1,1), (8,9), (11,13), (20,27), (17,22), (13,16), (15,19), (7,8), (21,29), (10,12), (18,24), (6,7), (5,6), (12,15), (16,21), (14,18), (9,11), (19,26), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint28Paths3_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (1128823/35200) (⟨0, by decide⟩ : Fin 22) (75651/3200)
      ramseyMidpoint28Paths3 = true := by decide +kernel

private def ramseyMidpoint28Paths4 : List (RamseyCell 22) := [
  ⟨(146367/4480), [(1,1), (15,19), (21,29), (13,16), (18,24), (7,8), (10,12), (6,7), (16,21), (12,15), (19,26), (14,18), (5,6), (9,11), (4,5), (20,28), (17,23), (3,4), (11,14), (2,3), (8,10)]⟩,
  ⟨33, [(7,8), (10,12), (16,21), (19,26), (12,15), (6,7), (14,18), (20,28), (9,11), (5,6), (17,23), (21,30), (4,5), (11,14), (15,20), (8,10), (3,4), (13,17), (2,3), (18,25), (1,2)]⟩
]
private theorem ramseyMidpoint28Paths4_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (1128823/35200)
      ramseyMidpoint28Paths4 = true := by decide +kernel

private def ramseyMidpoint28Join0 := ramseyMidpoint28Paths0 ++ ramseyMidpoint28Paths1
private theorem ramseyMidpoint28Join0_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (360461/22400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Join0 = true := ramseyCellCheck_append ramseyMidpoint28Paths0_checked ramseyMidpoint28Paths1_checked

private def ramseyMidpoint28Join1 := ramseyMidpoint28Paths2 ++ ramseyMidpoint28Paths3
private theorem ramseyMidpoint28Join1_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (1128823/35200) (⟨0, by decide⟩ : Fin 22) (360461/22400)
      ramseyMidpoint28Join1 = true := ramseyCellCheck_append ramseyMidpoint28Paths2_checked ramseyMidpoint28Paths3_checked

private def ramseyMidpoint28Join2 := ramseyMidpoint28Join0 ++ ramseyMidpoint28Join1
private theorem ramseyMidpoint28Join2_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (1128823/35200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Join2 = true := ramseyCellCheck_append ramseyMidpoint28Join0_checked ramseyMidpoint28Join1_checked

private def ramseyMidpoint28Join3 := ramseyMidpoint28Join2 ++ ramseyMidpoint28Paths4
private theorem ramseyMidpoint28Join3_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Join3 = true := ramseyCellCheck_append ramseyMidpoint28Join2_checked ramseyMidpoint28Paths4_checked

private theorem ramseyMidpoint28 : ramseyMaxGap 33 22 (2027/3200) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint28Join3_checked
  have h := ramseyBound_of_numericCover 33 (2027/3200) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab28 :
    ∀ u ∈ Set.Icc ((101/160) : ℝ) (1017/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (101/160) (1017/1600)
  convert ramseyMidpoint28 using 1 <;> norm_num

private def ramseyMidpoint29Paths0 : List (RamseyCell 22) := [
  ⟨(2061/2560), [(14,4), (20,8), (12,3), (6,1), (17,6), (21,9), (9,2), (5,1), (15,5), (11,3), (18,7), (13,4), (4,1), (8,2), (3,1), (19,8), (16,6), (2,1), (1,1), (10,3), (7,2)]⟩,
  ⟨(9513/6400), [(6,1), (18,7), (9,2), (15,5), (11,3), (13,4), (5,1), (19,8), (8,2), (16,6), (4,1), (20,9), (10,3), (3,1), (14,5), (21,10), (12,4), (7,2), (17,7), (2,1), (1,1)]⟩,
  ⟨(19363/8960), [(13,4), (11,3), (16,6), (20,9), (5,1), (8,2), (21,10), (14,5), (4,1), (17,7), (10,3), (12,4), (3,1), (7,2), (18,8), (2,1), (15,6), (1,1), (9,3), (6,2), (19,9)]⟩,
  ⟨(24357/8960), [(5,1), (17,7), (8,2), (14,5), (10,3), (12,4), (4,1), (18,8), (7,2), (15,6), (3,1), (19,9), (9,3), (2,1), (13,5), (20,10), (11,4), (6,2), (16,7), (1,1), (21,11)]⟩,
  ⟨(30773/8960), [(8,2), (5,1), (18,8), (12,4), (10,3), (15,6), (19,9), (4,1), (7,2), (20,10), (13,5), (3,1), (21,11), (16,7), (9,3), (11,4), (2,1), (6,2), (17,8), (1,1), (14,6)]⟩,
  ⟨(86111/21760), [(20,10), (21,11), (4,1), (16,7), (7,2), (13,5), (9,3), (11,4), (3,1), (17,8), (6,2), (14,6), (2,1), (18,9), (8,3), (1,1), (12,5), (19,10), (10,4), (5,2), (15,7)]⟩,
  ⟨(48563/10240), [(13,5), (7,2), (4,1), (17,8), (11,4), (9,3), (14,6), (18,9), (3,1), (6,2), (19,10), (12,5), (2,1), (20,11), (15,7), (8,3), (21,12), (10,4), (1,1), (5,2), (16,8)]⟩,
  ⟨(33963/6400), [(11,4), (18,9), (9,3), (4,1), (14,6), (19,10), (20,11), (21,12), (3,1), (15,7), (6,2), (12,5), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3)]⟩,
  ⟨(23597/3840), [(4,1), (15,7), (12,5), (6,2), (3,1), (16,8), (10,4), (8,3), (17,9), (13,6), (2,1), (5,2), (18,10), (19,11), (11,5), (1,1), (14,7), (7,3), (20,12), (21,13), (9,4)]⟩,
  ⟨(69683/10240), [(10,4), (6,2), (17,9), (8,3), (13,6), (3,1), (18,10), (19,11), (20,12), (21,13), (14,7), (2,1), (11,5), (5,2), (9,4), (7,3), (15,8), (1,1), (12,6), (4,2), (16,9)]⟩,
  ⟨(67913/8960), [(8,3), (14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (2,1), (7,3), (16,9), (12,6), (17,10), (1,1), (4,2), (18,11), (10,5), (19,12), (13,7), (21,14), (20,13), (6,3)]⟩,
  ⟨(73013/8960), [(11,5), (3,1), (15,8), (16,9), (9,4), (5,2), (7,3), (12,6), (2,1), (17,10), (18,11), (21,14), (19,12), (20,13), (13,7), (1,1), (10,5), (4,2), (8,4), (6,3), (14,8)]⟩
]
private theorem ramseyMidpoint29Paths0_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (73013/8960) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint29Paths0 = true := by decide +kernel

private def ramseyMidpoint29Paths1 : List (RamseyCell 22) := [
  ⟨(58413/6400), [(3,1), (12,6), (9,4), (5,2), (7,3), (13,7), (2,1), (10,5), (14,8), (4,2), (8,4), (15,9), (6,3), (1,1), (11,6), (16,10), (17,11), (21,15), (18,12), (20,14), (19,13)]⟩,
  ⟨(50403/5120), [(13,7), (7,3), (5,2), (14,8), (10,5), (2,1), (15,9), (21,15), (16,10), (8,4), (11,6), (20,14), (4,2), (17,11), (19,13), (18,12), (6,3), (1,1), (12,7), (9,5), (3,2)]⟩,
  ⟨(13541/1280), [(21,15), (15,9), (20,14), (16,10), (19,13), (17,11), (18,12), (11,6), (8,4), (2,1), (6,3), (4,2), (12,7), (9,5), (1,1), (13,8), (7,4), (3,2), (14,9), (5,3), (10,6)]⟩,
  ⟨(74713/6400), [(8,4), (12,7), (2,1), (6,3), (13,8), (21,16), (4,2), (9,5), (14,9), (20,15), (15,10), (19,14), (16,11), (18,13), (17,12), (1,1), (10,6), (7,4), (3,2), (5,3), (11,7)]⟩,
  ⟨(15691/1280), [(20,15), (13,8), (6,3), (19,14), (14,9), (9,5), (2,1), (18,13), (15,10), (4,2), (17,12), (16,11), (10,6), (7,4), (1,1), (11,7), (5,3), (3,2), (8,5), (21,17), (12,8)]⟩,
  ⟨(318501/24320), [(4,2), (2,1), (10,6), (7,4), (21,17), (11,7), (5,3), (20,16), (1,1), (12,8), (3,2), (8,5), (19,15), (13,9), (18,14), (14,10), (17,13), (15,11), (16,12), (9,6), (6,4)]⟩,
  ⟨(124963/8960), [(4,2), (2,1), (20,16), (11,7), (7,4), (19,15), (12,8), (18,14), (13,9), (5,3), (17,13), (8,5), (14,10), (16,12), (15,11), (1,1), (3,2), (9,6), (6,4), (21,18), (10,7)]⟩,
  ⟨(37261/2560), [(2,1), (7,4), (18,14), (12,8), (17,13), (13,9), (16,12), (14,10), (15,11), (8,5), (5,3), (3,2), (1,1), (21,18), (9,6), (6,4), (20,17), (10,7), (19,16), (11,8), (4,3)]⟩,
  ⟨(136373/8960), [(21,18), (2,1), (8,5), (5,3), (20,17), (9,6), (19,16), (3,2), (1,1), (10,7), (6,4), (18,15), (11,8), (17,14), (12,9), (16,13), (13,10), (4,3), (15,12), (7,5), (14,11)]⟩,
  ⟨(20177/1280), [(8,5), (19,16), (5,3), (9,6), (18,15), (10,7), (3,2), (17,14), (6,4), (1,1), (11,8), (16,13), (12,9), (15,12), (13,10), (21,19), (14,11), (7,5), (4,3), (20,18), (2,2)]⟩,
  ⟨(232671/14080), [(9,6), (5,3), (17,14), (10,7), (21,19), (16,13), (11,8), (15,12), (12,9), (3,2), (14,11), (6,4), (13,10), (20,18), (1,1), (7,5), (4,3), (19,17), (8,6), (18,16), (2,2)]⟩,
  ⟨(21807/1280), [(10,7), (15,12), (11,8), (14,11), (12,9), (20,18), (13,10), (6,4), (3,2), (19,17), (1,1), (7,5), (18,16), (4,3), (8,6), (17,15), (21,20), (9,7), (2,2), (16,14), (5,4)]⟩
]
private theorem ramseyMidpoint29Paths1_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (21807/1280) (⟨0, by decide⟩ : Fin 22) (73013/8960)
      ramseyMidpoint29Paths1 = true := by decide +kernel

private def ramseyMidpoint29Paths2 : List (RamseyCell 22) := [
  ⟨(250601/14080), [(6,4), (3,2), (18,16), (7,5), (21,20), (17,15), (1,1), (8,6), (4,3), (16,14), (9,7), (20,19), (15,13), (10,8), (14,12), (11,9), (2,2), (13,11), (5,4), (12,10), (19,18)]⟩,
  ⟨(165157/8960), [(6,4), (17,15), (3,2), (7,5), (16,14), (20,19), (8,6), (1,1), (15,13), (4,3), (9,7), (14,12), (10,8), (13,11), (19,18), (11,9), (12,10), (5,4), (2,2), (18,17), (21,21)]⟩,
  ⟨(194563/10240), [(20,19), (16,14), (7,5), (3,2), (15,13), (8,6), (14,12), (19,18), (9,7), (1,1), (4,3), (13,11), (10,8), (12,10), (11,9), (18,17), (21,21), (5,4), (2,2), (17,16), (6,5)]⟩,
  ⟨(176913/8960), [(3,2), (8,6), (13,11), (9,7), (21,21), (12,10), (18,17), (10,8), (11,9), (4,3), (1,1), (17,16), (20,20), (5,4), (16,15), (2,2), (6,5), (15,14), (19,19), (7,6), (14,13)]⟩,
  ⟨(207603/10240), [(3,2), (11,9), (10,8), (17,16), (20,20), (4,3), (1,1), (16,15), (5,4), (19,19), (15,14), (6,5), (2,2), (14,13), (21,22), (7,6), (18,18), (13,12), (8,7), (12,11), (9,8)]⟩,
  ⟨(269263/12800), [(16,15), (19,19), (4,3), (15,14), (21,22), (1,1), (5,4), (14,13), (18,18), (6,5), (13,12), (2,2), (7,6), (12,11), (8,7), (20,21), (11,10), (17,17), (9,8), (10,9), (3,3)]⟩,
  ⟨(220643/10240), [(21,22), (15,14), (4,3), (18,18), (14,13), (5,4), (1,1), (13,12), (6,5), (20,21), (12,11), (17,17), (7,6), (11,10), (2,2), (8,7), (10,9), (9,8), (16,16), (19,20), (3,3)]⟩,
  ⟨(199733/8960), [(4,3), (20,21), (13,12), (17,17), (5,4), (12,11), (1,1), (6,5), (11,10), (7,6), (10,9), (19,20), (8,7), (16,16), (9,8), (2,2), (21,23), (15,15), (18,19), (3,3), (14,14)]⟩,
  ⟨(233683/10240), [(12,11), (5,4), (19,20), (11,10), (16,16), (6,5), (21,23), (10,9), (1,1), (7,6), (9,8), (8,7), (15,15), (18,19), (2,2), (20,22), (14,14), (3,3), (17,18), (13,13), (4,4)]⟩,
  ⟨(151043/6400), [(5,4), (10,9), (6,5), (9,8), (18,19), (7,6), (15,15), (8,7), (1,1), (20,22), (14,14), (17,18), (2,2), (13,13), (3,3), (19,21), (21,24), (12,12), (16,17), (4,4), (11,11)]⟩,
  ⟨(93581/3840), [(14,14), (17,18), (21,24), (19,21), (1,1), (13,13), (16,17), (2,2), (12,12), (18,20), (3,3), (11,11), (20,23), (15,16), (4,4), (10,10), (5,5), (9,9), (6,6), (8,8), (7,7)]⟩,
  ⟨(159367/6400), [(13,13), (16,17), (1,1), (12,12), (18,20), (20,23), (2,2), (15,16), (11,11), (3,3), (10,10), (4,4), (17,19), (9,9), (14,15), (21,25), (5,5), (8,8), (6,6), (19,22), (7,7)]⟩
]
private theorem ramseyMidpoint29Paths2_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (159367/6400) (⟨0, by decide⟩ : Fin 22) (21807/1280)
      ramseyMidpoint29Paths2 = true := by decide +kernel

private def ramseyMidpoint29Paths3 : List (RamseyCell 22) := [
  ⟨(327803/12800), [(12,12), (15,16), (1,1), (11,11), (17,19), (21,25), (2,2), (10,10), (19,22), (14,15), (3,3), (9,9), (4,4), (8,8), (5,5), (7,7), (6,6), (13,14), (16,18), (18,21), (20,24)]⟩,
  ⟨(100621/3840), [(11,11), (17,19), (19,22), (1,1), (10,10), (14,15), (2,2), (9,9), (3,3), (8,8), (16,18), (13,14), (4,4), (7,7), (20,24), (5,5), (6,6), (18,21), (12,13), (15,17), (21,26)]⟩,
  ⟨(241973/8960), [(10,10), (16,18), (1,1), (20,24), (9,9), (18,21), (13,14), (2,2), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (12,13), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16)]⟩,
  ⟨(353743/12800), [(9,9), (21,26), (1,1), (8,8), (15,17), (2,2), (7,7), (12,13), (19,23), (3,3), (6,6), (17,20), (4,4), (5,5), (11,12), (14,16), (20,25), (10,11), (16,19), (18,22), (13,15)]⟩,
  ⟨(36811/1280), [(17,20), (12,13), (7,7), (1,1), (6,6), (2,2), (5,5), (3,3), (4,4), (11,12), (20,25), (14,16), (18,22), (16,19), (10,11), (21,27), (13,15), (9,10), (19,24), (15,18), (8,9)]⟩,
  ⟨(189017/6400), [(21,27), (6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (10,11), (13,15), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (7,8), (14,17), (18,23), (16,20), (11,13)]⟩,
  ⟨(116087/3840), [(5,5), (13,15), (10,11), (1,1), (17,21), (4,4), (2,2), (3,3), (15,18), (20,26), (9,10), (12,14), (18,23), (21,28), (8,9), (14,17), (16,20), (7,8), (11,13), (19,25), (6,7)]⟩,
  ⟨(199593/6400), [(3,3), (1,1), (2,2), (21,28), (18,23), (9,10), (12,14), (16,20), (14,17), (8,9), (19,25), (11,13), (7,8), (17,22), (13,16), (6,7), (15,19), (20,27), (10,12), (5,6), (4,5)]⟩,
  ⟨(450251/14080), [(2,2), (1,1), (8,9), (11,13), (20,27), (17,22), (13,16), (15,19), (7,8), (21,29), (10,12), (18,24), (6,7), (5,6), (12,15), (16,21), (14,18), (9,11), (19,26), (4,5), (3,4)]⟩,
  ⟨(125867/3840), [(1,1), (13,16), (18,24), (7,8), (10,12), (16,21), (19,26), (6,7), (12,15), (14,18), (5,6), (9,11), (20,28), (17,23), (4,5), (3,4), (11,14), (21,30), (8,10), (15,20), (2,3)]⟩,
  ⟨33, [(7,8), (10,12), (16,21), (19,26), (12,15), (6,7), (14,18), (20,28), (9,11), (5,6), (17,23), (21,30), (4,5), (11,14), (15,20), (8,10), (3,4), (13,17), (2,3), (18,25), (1,2)]⟩
]
private theorem ramseyMidpoint29Paths3_checked :
    ramseyCellCheck 33 (163/256) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (159367/6400)
      ramseyMidpoint29Paths3 = true := by decide +kernel

private def ramseyMidpoint29Join0 := ramseyMidpoint29Paths0 ++ ramseyMidpoint29Paths1
private theorem ramseyMidpoint29Join0_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (21807/1280) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint29Join0 = true := ramseyCellCheck_append ramseyMidpoint29Paths0_checked ramseyMidpoint29Paths1_checked

private def ramseyMidpoint29Join1 := ramseyMidpoint29Paths2 ++ ramseyMidpoint29Paths3
private theorem ramseyMidpoint29Join1_checked :
    ramseyCellCheck 33 (163/256) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (21807/1280)
      ramseyMidpoint29Join1 = true := ramseyCellCheck_append ramseyMidpoint29Paths2_checked ramseyMidpoint29Paths3_checked

private def ramseyMidpoint29Join2 := ramseyMidpoint29Join0 ++ ramseyMidpoint29Join1
private theorem ramseyMidpoint29Join2_checked :
    ramseyCellCheck 33 (163/256) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint29Join2 = true := ramseyCellCheck_append ramseyMidpoint29Join0_checked ramseyMidpoint29Join1_checked

private theorem ramseyMidpoint29 : ramseyMaxGap 33 22 (163/256) ≤ (5043/640) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint29Join2_checked
  have h := ramseyBound_of_numericCover 33 (163/256) (5043/640) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab29 :
    ∀ u ∈ Set.Icc ((1017/1600) : ℝ) (2041/3200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1017/1600) (2041/3200)
  convert ramseyMidpoint29 using 1 <;> norm_num

private def ramseyMidpoint30Paths0 : List (RamseyCell 22) := [
  ⟨(11687/15360), [(14,4), (20,8), (12,3), (6,1), (17,6), (21,9), (9,2), (5,1), (15,5), (11,3), (18,7), (13,4), (4,1), (8,2), (3,1), (19,8), (16,6), (2,1), (1,1), (10,3), (7,2)]⟩,
  ⟨(18473/12800), [(6,1), (18,7), (9,2), (15,5), (11,3), (13,4), (5,1), (19,8), (8,2), (16,6), (4,1), (20,9), (10,3), (3,1), (14,5), (21,10), (12,4), (7,2), (17,7), (2,1), (1,1)]⟩,
  ⟨(191663/89600), [(13,4), (11,3), (16,6), (20,9), (5,1), (8,2), (21,10), (14,5), (4,1), (17,7), (10,3), (12,4), (3,1), (7,2), (18,8), (2,1), (15,6), (1,1), (9,3), (6,2), (19,9)]⟩,
  ⟨(722219/268800), [(5,1), (17,7), (8,2), (14,5), (10,3), (12,4), (4,1), (18,8), (7,2), (15,6), (3,1), (19,9), (9,3), (2,1), (13,5), (20,10), (11,4), (6,2), (16,7), (1,1), (21,11)]⟩,
  ⟨(306057/89600), [(8,2), (5,1), (18,8), (12,4), (10,3), (15,6), (19,9), (4,1), (7,2), (20,10), (13,5), (3,1), (21,11), (16,7), (9,3), (11,4), (2,1), (6,2), (17,8), (1,1), (14,6)]⟩,
  ⟨(170591/43520), [(20,10), (21,11), (4,1), (16,7), (7,2), (13,5), (9,3), (11,4), (3,1), (17,8), (6,2), (14,6), (2,1), (18,9), (8,3), (1,1), (12,5), (19,10), (10,4), (5,2), (15,7)]⟩,
  ⟨(483327/102400), [(13,5), (7,2), (4,1), (17,8), (11,4), (9,3), (14,6), (18,9), (3,1), (6,2), (19,10), (12,5), (2,1), (20,11), (15,7), (8,3), (21,12), (10,4), (1,1), (5,2), (16,8)]⟩,
  ⟨(67499/12800), [(11,4), (18,9), (9,3), (4,1), (14,6), (19,10), (20,11), (21,12), (3,1), (15,7), (6,2), (12,5), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3)]⟩,
  ⟨(706979/115200), [(4,1), (15,7), (12,5), (6,2), (3,1), (16,8), (10,4), (8,3), (17,9), (13,6), (2,1), (5,2), (18,10), (19,11), (11,5), (1,1), (14,7), (7,3), (20,12), (21,13), (9,4)]⟩,
  ⟨(694527/102400), [(10,4), (6,2), (17,9), (8,3), (13,6), (3,1), (18,10), (19,11), (20,12), (21,13), (14,7), (2,1), (11,5), (5,2), (9,4), (7,3), (15,8), (1,1), (12,6), (4,2), (16,9)]⟩,
  ⟨(675693/89600), [(8,3), (14,7), (3,1), (11,5), (15,8), (5,2), (9,4), (2,1), (7,3), (16,9), (12,6), (17,10), (1,1), (4,2), (18,11), (19,12), (10,5), (13,7), (21,14), (20,13), (6,3)]⟩,
  ⟨(728457/89600), [(11,5), (3,1), (15,8), (16,9), (9,4), (5,2), (7,3), (12,6), (2,1), (17,10), (18,11), (21,14), (19,12), (20,13), (13,7), (1,1), (10,5), (4,2), (8,4), (6,3), (14,8)]⟩
]
private theorem ramseyMidpoint30Paths0_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (728457/89600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Paths0 = true := by decide +kernel

private def ramseyMidpoint30Paths1 : List (RamseyCell 22) := [
  ⟨(4661/512), [(3,1), (12,6), (9,4), (5,2), (7,3), (13,7), (2,1), (10,5), (14,8), (4,2), (8,4), (15,9), (1,1), (6,3), (11,6), (16,10), (17,11), (21,15), (18,12), (20,14), (19,13)]⟩,
  ⟨(503407/51200), [(13,7), (7,3), (5,2), (14,8), (10,5), (2,1), (15,9), (21,15), (16,10), (8,4), (11,6), (20,14), (4,2), (17,11), (19,13), (18,12), (6,3), (1,1), (12,7), (9,5), (3,2)]⟩,
  ⟨(977317/89600), [(15,9), (20,14), (16,10), (19,13), (17,11), (18,12), (11,6), (8,4), (2,1), (6,3), (4,2), (12,7), (9,5), (1,1), (13,8), (14,9), (7,4), (3,2), (5,3), (21,16), (10,6)]⟩,
  ⟨(149209/12800), [(8,4), (12,7), (2,1), (6,3), (13,8), (21,16), (4,2), (9,5), (14,9), (20,15), (15,10), (19,14), (16,11), (18,13), (17,12), (1,1), (10,6), (7,4), (3,2), (5,3), (11,7)]⟩,
  ⟨(469477/38400), [(20,15), (13,8), (6,3), (19,14), (14,9), (9,5), (2,1), (18,13), (15,10), (4,2), (17,12), (16,11), (10,6), (7,4), (1,1), (11,7), (5,3), (3,2), (8,5), (21,17), (12,8)]⟩,
  ⟨(165551/12800), [(6,3), (2,1), (4,2), (10,6), (7,4), (21,17), (11,7), (1,1), (5,3), (20,16), (12,8), (3,2), (8,5), (19,15), (13,9), (18,14), (14,10), (17,13), (15,11), (16,12), (9,6)]⟩,
  ⟨(518503/38400), [(21,17), (10,6), (4,2), (2,1), (7,4), (20,16), (11,7), (19,15), (12,8), (5,3), (18,14), (13,9), (8,5), (1,1), (17,13), (14,10), (3,2), (16,12), (15,11), (9,6), (6,4)]⟩,
  ⟨(1438783/102400), [(20,16), (4,2), (2,1), (11,7), (7,4), (19,15), (12,8), (18,14), (13,9), (17,13), (14,10), (16,12), (5,3), (15,11), (8,5), (1,1), (3,2), (9,6), (21,18), (6,4), (10,7)]⟩,
  ⟨(1320499/89600), [(13,9), (2,1), (16,12), (14,10), (15,11), (8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (1,1), (6,4), (10,7), (19,16), (11,8), (18,15), (4,3), (12,9), (17,14), (7,5)]⟩,
  ⟨(1569519/102400), [(2,1), (8,5), (20,17), (5,3), (9,6), (19,16), (3,2), (10,7), (18,15), (1,1), (6,4), (11,8), (17,14), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3)]⟩,
  ⟨(1434893/89600), [(5,3), (9,6), (18,15), (10,7), (17,14), (3,2), (11,8), (16,13), (6,4), (21,19), (12,9), (1,1), (15,12), (13,10), (14,11), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2)]⟩,
  ⟨(340051/20480), [(5,3), (21,19), (10,7), (16,13), (11,8), (15,12), (12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (1,1), (7,5), (19,17), (4,3), (8,6), (18,16), (2,2), (9,7), (17,15)]⟩
]
private theorem ramseyMidpoint30Paths1_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (340051/20480) (⟨0, by decide⟩ : Fin 22) (728457/89600)
      ramseyMidpoint30Paths1 = true := by decide +kernel

private def ramseyMidpoint30Paths2 : List (RamseyCell 22) := [
  ⟨(1549287/89600), [(12,9), (13,10), (6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (4,3), (8,6), (21,20), (17,15), (9,7), (16,14), (2,2), (10,8), (15,13), (5,4), (20,19), (11,9), (14,12)]⟩,
  ⟨(1830991/102400), [(6,4), (18,16), (3,2), (21,20), (7,5), (17,15), (1,1), (8,6), (16,14), (4,3), (20,19), (9,7), (15,13), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2)]⟩,
  ⟨(66099/3584), [(17,15), (3,2), (7,5), (16,14), (20,19), (8,6), (15,13), (1,1), (9,7), (4,3), (14,12), (19,18), (10,8), (13,11), (11,9), (12,10), (5,4), (2,2), (18,17), (21,21), (6,5)]⟩,
  ⟨(1941647/102400), [(20,19), (16,14), (7,5), (3,2), (15,13), (8,6), (14,12), (19,18), (9,7), (1,1), (4,3), (13,11), (10,8), (12,10), (11,9), (18,17), (21,21), (5,4), (2,2), (17,16), (6,5)]⟩,
  ⟨(1766869/89600), [(3,2), (8,6), (13,11), (9,7), (21,21), (12,10), (18,17), (10,8), (11,9), (4,3), (1,1), (17,16), (20,20), (5,4), (16,15), (2,2), (6,5), (15,14), (19,19), (7,6), (14,13)]⟩,
  ⟨(2072383/102400), [(3,2), (11,9), (10,8), (17,16), (20,20), (4,3), (1,1), (16,15), (5,4), (19,19), (15,14), (6,5), (2,2), (14,13), (21,22), (7,6), (18,18), (13,12), (8,7), (12,11), (9,8)]⟩,
  ⟨(537679/25600), [(16,15), (19,19), (4,3), (15,14), (21,22), (1,1), (5,4), (14,13), (18,18), (6,5), (13,12), (2,2), (7,6), (12,11), (8,7), (20,21), (11,10), (17,17), (9,8), (10,9), (3,3)]⟩,
  ⟨(2203119/102400), [(21,22), (15,14), (4,3), (18,18), (14,13), (5,4), (1,1), (13,12), (6,5), (20,21), (12,11), (17,17), (7,6), (2,2), (11,10), (8,7), (10,9), (9,8), (16,16), (19,20), (3,3)]⟩,
  ⟨(1702747/76800), [(4,3), (20,21), (13,12), (17,17), (5,4), (12,11), (1,1), (6,5), (11,10), (7,6), (10,9), (8,7), (19,20), (16,16), (9,8), (2,2), (21,23), (15,15), (3,3), (18,19), (14,14)]⟩,
  ⟨(174161/7680), [(4,3), (12,11), (5,4), (19,20), (11,10), (6,5), (16,16), (1,1), (10,9), (7,6), (21,23), (9,8), (8,7), (15,15), (2,2), (18,19), (14,14), (3,3), (20,22), (17,18), (13,13)]⟩,
  ⟨(1800799/76800), [(5,4), (10,9), (6,5), (9,8), (7,6), (18,19), (15,15), (8,7), (1,1), (20,22), (14,14), (2,2), (17,18), (13,13), (3,3), (19,21), (21,24), (12,12), (16,17), (4,4), (11,11)]⟩,
  ⟨(919831/38400), [(9,8), (6,5), (20,22), (8,7), (7,6), (14,14), (1,1), (17,18), (13,13), (2,2), (19,21), (21,24), (16,17), (12,12), (3,3), (11,11), (4,4), (18,20), (10,10), (5,5), (15,16)]⟩
]
private theorem ramseyMidpoint30Paths2_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (919831/38400) (⟨0, by decide⟩ : Fin 22) (340051/20480)
      ramseyMidpoint30Paths2 = true := by decide +kernel

private def ramseyMidpoint30Paths3 : List (RamseyCell 22) := [
  ⟨(2206857/89600), [(17,18), (21,24), (19,21), (13,13), (1,1), (16,17), (12,12), (2,2), (18,20), (11,11), (3,3), (20,23), (15,16), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (7,7), (14,15)]⟩,
  ⟨(4201963/166400), [(16,17), (12,12), (1,1), (18,20), (20,23), (15,16), (11,11), (2,2), (10,10), (3,3), (17,19), (9,9), (4,4), (14,15), (21,25), (8,8), (5,5), (19,22), (7,7), (6,6), (13,14)]⟩,
  ⟨(1996903/76800), [(15,16), (11,11), (1,1), (21,25), (17,19), (10,10), (2,2), (19,22), (14,15), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (13,14), (16,18), (20,24), (18,21), (12,13)]⟩,
  ⟨(3094301/115200), [(10,10), (1,1), (9,9), (16,18), (20,24), (18,21), (2,2), (13,14), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (12,13), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16)]⟩,
  ⟨(1054051/38400), [(9,9), (13,14), (1,1), (21,26), (8,8), (2,2), (7,7), (15,17), (12,13), (3,3), (6,6), (19,23), (4,4), (5,5), (17,20), (11,12), (14,16), (20,25), (10,11), (16,19), (18,22)]⟩,
  ⟨(3241379/115200), [(8,8), (15,17), (19,23), (17,20), (1,1), (12,13), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (11,12), (14,16), (20,25), (16,19), (18,22), (10,11), (13,15), (21,27), (9,10)]⟩,
  ⟨(2208103/76800), [(7,7), (1,1), (20,25), (6,6), (2,2), (14,16), (5,5), (11,12), (3,3), (4,4), (18,22), (16,19), (21,27), (10,11), (13,15), (9,10), (19,24), (15,18), (17,21), (8,9), (12,14)]⟩,
  ⟨(226511/7680), [(21,27), (6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (10,11), (13,15), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (7,8), (14,17), (18,23), (16,20), (11,13)]⟩,
  ⟨(3479033/115200), [(5,5), (13,15), (10,11), (1,1), (4,4), (17,21), (2,2), (3,3), (15,18), (20,26), (9,10), (12,14), (18,23), (21,28), (8,9), (14,17), (16,20), (7,8), (11,13), (19,25), (6,7)]⟩,
  ⟨(1201129/38400), [(3,3), (1,1), (2,2), (21,28), (18,23), (9,10), (12,14), (16,20), (14,17), (8,9), (19,25), (11,13), (7,8), (17,22), (13,16), (6,7), (20,27), (15,19), (10,12), (5,6), (4,5)]⟩,
  ⟨(4496119/140800), [(2,2), (1,1), (8,9), (11,13), (20,27), (17,22), (13,16), (15,19), (7,8), (21,29), (10,12), (18,24), (6,7), (5,6), (12,15), (16,21), (14,18), (9,11), (19,26), (4,5), (3,4)]⟩,
  ⟨(3773189/115200), [(1,1), (13,16), (18,24), (7,8), (10,12), (16,21), (19,26), (6,7), (12,15), (14,18), (5,6), (9,11), (20,28), (17,23), (4,5), (3,4), (11,14), (21,30), (8,10), (2,3), (15,20)]⟩
]
private theorem ramseyMidpoint30Paths3_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (3773189/115200) (⟨0, by decide⟩ : Fin 22) (919831/38400)
      ramseyMidpoint30Paths3 = true := by decide +kernel

private def ramseyMidpoint30Paths4 : List (RamseyCell 22) := [
  ⟨33, [(7,8), (10,12), (16,21), (19,26), (12,15), (14,18), (6,7), (20,28), (9,11), (5,6), (17,23), (21,30), (4,5), (11,14), (15,20), (8,10), (3,4), (13,17), (18,25), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint30Paths4_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) 33 (⟨0, by decide⟩ : Fin 22) (3773189/115200)
      ramseyMidpoint30Paths4 = true := by decide +kernel

private def ramseyMidpoint30Join0 := ramseyMidpoint30Paths0 ++ ramseyMidpoint30Paths1
private theorem ramseyMidpoint30Join0_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (340051/20480) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Join0 = true := ramseyCellCheck_append ramseyMidpoint30Paths0_checked ramseyMidpoint30Paths1_checked

private def ramseyMidpoint30Join1 := ramseyMidpoint30Paths2 ++ ramseyMidpoint30Paths3
private theorem ramseyMidpoint30Join1_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (3773189/115200) (⟨0, by decide⟩ : Fin 22) (340051/20480)
      ramseyMidpoint30Join1 = true := ramseyCellCheck_append ramseyMidpoint30Paths2_checked ramseyMidpoint30Paths3_checked

private def ramseyMidpoint30Join2 := ramseyMidpoint30Join0 ++ ramseyMidpoint30Join1
private theorem ramseyMidpoint30Join2_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (3773189/115200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Join2 = true := ramseyCellCheck_append ramseyMidpoint30Join0_checked ramseyMidpoint30Join1_checked

private def ramseyMidpoint30Join3 := ramseyMidpoint30Join2 ++ ramseyMidpoint30Paths4
private theorem ramseyMidpoint30Join3_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Join3 = true := ramseyCellCheck_append ramseyMidpoint30Join2_checked ramseyMidpoint30Paths4_checked

private theorem ramseyMidpoint30 : ramseyMaxGap 33 22 (8171/12800) ≤ (10163/1280) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint30Join3_checked
  have h := ramseyBound_of_numericCover 33 (8171/12800) (10163/1280) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab30 :
    ∀ u ∈ Set.Icc ((2041/3200) : ℝ) (4089/6400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (2041/3200) (4089/6400)
  convert ramseyMidpoint30 using 1 <;> norm_num

private def ramseyMidpoint31Paths0 : List (RamseyCell 22) := [
  ⟨(27277/43520), [(7,1), (14,4), (20,8), (12,3), (6,1), (17,6), (21,9), (9,2), (5,1), (15,5), (11,3), (18,7), (13,4), (4,1), (8,2), (3,1), (19,8), (2,1), (16,6), (1,1), (10,3)]⟩,
  ⟨(56099/43520), [(6,1), (9,2), (15,5), (18,7), (11,3), (13,4), (5,1), (19,8), (8,2), (4,1), (16,6), (20,9), (3,1), (10,3), (14,5), (7,2), (2,1), (12,4), (21,10), (17,7), (1,1)]⟩,
  ⟨(84921/43520), [(6,1), (19,8), (13,4), (11,3), (16,6), (5,1), (20,9), (8,2), (21,10), (4,1), (14,5), (10,3), (17,7), (12,4), (3,1), (7,2), (2,1), (18,8), (15,6), (1,1), (9,3)]⟩,
  ⟨(111757/43520), [(5,1), (8,2), (17,7), (14,5), (10,3), (12,4), (4,1), (18,8), (7,2), (15,6), (3,1), (19,9), (2,1), (9,3), (13,5), (20,10), (6,2), (11,4), (1,1), (16,7), (21,11)]⟩,
  ⟨(140579/43520), [(8,2), (5,1), (18,8), (12,4), (10,3), (4,1), (15,6), (19,9), (7,2), (20,10), (3,1), (13,5), (21,11), (9,3), (16,7), (11,4), (2,1), (6,2), (1,1), (17,8), (14,6)]⟩,
  ⟨(33483/8704), [(10,3), (15,6), (20,10), (21,11), (4,1), (7,2), (16,7), (13,5), (9,3), (11,4), (3,1), (17,8), (6,2), (2,1), (14,6), (18,9), (1,1), (8,3), (12,5), (5,2), (19,10)]⟩,
  ⟨(196237/43520), [(16,7), (13,5), (7,2), (4,1), (17,8), (11,4), (9,3), (14,6), (18,9), (3,1), (6,2), (19,10), (2,1), (12,5), (20,11), (15,7), (8,3), (21,12), (10,4), (1,1), (5,2)]⟩,
  ⟨(67163/12800), [(11,4), (18,9), (9,3), (4,1), (14,6), (19,10), (20,11), (21,12), (3,1), (15,7), (6,2), (12,5), (8,3), (10,4), (2,1), (16,8), (5,2), (13,6), (1,1), (17,9), (7,3)]⟩,
  ⟨(141169/23040), [(4,1), (15,7), (12,5), (6,2), (3,1), (16,8), (10,4), (8,3), (17,9), (13,6), (2,1), (5,2), (18,10), (19,11), (11,5), (1,1), (14,7), (7,3), (20,12), (21,13), (9,4)]⟩,
  ⟨(138547/20480), [(10,4), (6,2), (17,9), (8,3), (13,6), (3,1), (18,10), (19,11), (20,12), (21,13), (14,7), (2,1), (11,5), (5,2), (9,4), (7,3), (15,8), (1,1), (12,6), (4,2), (16,9)]⟩,
  ⟨(41727/5632), [(13,6), (6,2), (19,11), (21,13), (20,12), (8,3), (3,1), (14,7), (11,5), (5,2), (2,1), (15,8), (9,4), (7,3), (16,9), (12,6), (1,1), (4,2), (17,10), (18,11), (10,5)]⟩,
  ⟨(145417/17920), [(11,5), (3,1), (15,8), (16,9), (9,4), (5,2), (7,3), (12,6), (2,1), (17,10), (18,11), (21,14), (19,12), (20,13), (13,7), (1,1), (10,5), (4,2), (8,4), (6,3), (14,8)]⟩
]
private theorem ramseyMidpoint31Paths0_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (145417/17920) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint31Paths0 = true := by decide +kernel

private def ramseyMidpoint31Paths1 : List (RamseyCell 22) := [
  ⟨(116273/12800), [(3,1), (12,6), (9,4), (5,2), (7,3), (13,7), (2,1), (10,5), (14,8), (4,2), (8,4), (15,9), (1,1), (6,3), (11,6), (16,10), (17,11), (21,15), (18,12), (20,14), (19,13)]⟩,
  ⟨(100547/10240), [(13,7), (7,3), (5,2), (14,8), (10,5), (2,1), (15,9), (21,15), (16,10), (8,4), (11,6), (20,14), (4,2), (17,11), (19,13), (18,12), (6,3), (1,1), (12,7), (9,5), (3,2)]⟩,
  ⟨(38979/3584), [(15,9), (20,14), (16,10), (19,13), (17,11), (18,12), (11,6), (8,4), (2,1), (6,3), (4,2), (12,7), (9,5), (1,1), (13,8), (14,9), (7,4), (3,2), (5,3), (21,16), (10,6)]⟩,
  ⟨(149013/12800), [(8,4), (12,7), (2,1), (6,3), (13,8), (21,16), (4,2), (9,5), (14,9), (20,15), (15,10), (19,14), (16,11), (18,13), (17,12), (1,1), (10,6), (7,4), (3,2), (5,3), (11,7)]⟩,
  ⟨(93677/7680), [(20,15), (13,8), (6,3), (19,14), (14,9), (9,5), (2,1), (18,13), (15,10), (4,2), (17,12), (16,11), (10,6), (7,4), (1,1), (11,7), (5,3), (3,2), (8,5), (21,17), (12,8)]⟩,
  ⟨(165383/12800), [(6,3), (2,1), (4,2), (10,6), (7,4), (21,17), (11,7), (1,1), (5,3), (20,16), (12,8), (3,2), (8,5), (19,15), (13,9), (18,14), (14,10), (17,13), (15,11), (16,12), (9,6)]⟩,
  ⟨(103499/7680), [(21,17), (10,6), (4,2), (2,1), (7,4), (20,16), (11,7), (19,15), (12,8), (5,3), (18,14), (13,9), (8,5), (1,1), (17,13), (14,10), (3,2), (16,12), (15,11), (9,6), (6,4)]⟩,
  ⟨(287219/20480), [(20,16), (4,2), (2,1), (11,7), (7,4), (19,15), (12,8), (18,14), (13,9), (17,13), (14,10), (16,12), (5,3), (15,11), (8,5), (1,1), (3,2), (9,6), (21,18), (6,4), (10,7)]⟩,
  ⟨(263649/17920), [(13,9), (2,1), (16,12), (14,10), (15,11), (8,5), (21,18), (5,3), (9,6), (20,17), (3,2), (1,1), (6,4), (10,7), (19,16), (11,8), (18,15), (4,3), (12,9), (17,14), (7,5)]⟩,
  ⟨(313411/20480), [(2,1), (8,5), (20,17), (5,3), (9,6), (19,16), (3,2), (10,7), (18,15), (1,1), (6,4), (11,8), (17,14), (12,9), (16,13), (13,10), (15,12), (14,11), (7,5), (21,19), (4,3)]⟩,
  ⟨(286567/17920), [(5,3), (9,6), (18,15), (10,7), (17,14), (3,2), (11,8), (16,13), (6,4), (21,19), (12,9), (1,1), (15,12), (13,10), (14,11), (7,5), (20,18), (4,3), (8,6), (19,17), (2,2)]⟩,
  ⟨(339603/20480), [(5,3), (21,19), (10,7), (16,13), (11,8), (15,12), (12,9), (14,11), (13,10), (6,4), (20,18), (3,2), (1,1), (7,5), (19,17), (4,3), (8,6), (18,16), (2,2), (9,7), (17,15)]⟩
]
private theorem ramseyMidpoint31Paths1_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (339603/20480) (⟨0, by decide⟩ : Fin 22) (145417/17920)
      ramseyMidpoint31Paths1 = true := by decide +kernel

private def ramseyMidpoint31Paths2 : List (RamseyCell 22) := [
  ⟨(61897/3584), [(12,9), (13,10), (6,4), (19,17), (3,2), (7,5), (18,16), (1,1), (4,3), (8,6), (21,20), (17,15), (9,7), (16,14), (2,2), (10,8), (15,13), (5,4), (20,19), (11,9), (14,12)]⟩,
  ⟨(73159/4096), [(6,4), (18,16), (3,2), (21,20), (7,5), (17,15), (1,1), (8,6), (16,14), (4,3), (20,19), (9,7), (15,13), (10,8), (14,12), (11,9), (13,11), (12,10), (5,4), (19,18), (2,2)]⟩,
  ⟨(988009/53760), [(6,4), (17,15), (3,2), (7,5), (16,14), (20,19), (8,6), (1,1), (15,13), (4,3), (9,7), (14,12), (10,8), (13,11), (19,18), (11,9), (12,10), (5,4), (2,2), (18,17), (21,21)]⟩,
  ⟨(387747/20480), [(20,19), (16,14), (7,5), (3,2), (15,13), (8,6), (14,12), (19,18), (9,7), (1,1), (4,3), (13,11), (10,8), (12,10), (11,9), (18,17), (21,21), (5,4), (2,2), (17,16), (6,5)]⟩,
  ⟨(353021/17920), [(3,2), (8,6), (13,11), (21,21), (9,7), (18,17), (12,10), (10,8), (11,9), (4,3), (1,1), (17,16), (20,20), (5,4), (16,15), (2,2), (6,5), (15,14), (19,19), (7,6), (14,13)]⟩,
  ⟨(413939/20480), [(3,2), (11,9), (10,8), (17,16), (20,20), (4,3), (1,1), (16,15), (5,4), (19,19), (15,14), (6,5), (2,2), (14,13), (21,22), (7,6), (18,18), (13,12), (8,7), (12,11), (9,8)]⟩,
  ⟨(537063/25600), [(16,15), (19,19), (4,3), (15,14), (21,22), (1,1), (5,4), (14,13), (18,18), (6,5), (13,12), (2,2), (7,6), (12,11), (8,7), (20,21), (11,10), (17,17), (9,8), (10,9), (3,3)]⟩,
  ⟨(440131/20480), [(21,22), (15,14), (4,3), (18,18), (14,13), (5,4), (1,1), (13,12), (6,5), (20,21), (12,11), (17,17), (7,6), (2,2), (11,10), (8,7), (10,9), (9,8), (16,16), (19,20), (3,3)]⟩,
  ⟨(340247/15360), [(4,3), (20,21), (13,12), (17,17), (5,4), (12,11), (1,1), (6,5), (11,10), (7,6), (10,9), (8,7), (19,20), (16,16), (9,8), (2,2), (21,23), (15,15), (3,3), (18,19), (14,14)]⟩,
  ⟨(870091/38400), [(4,3), (12,11), (5,4), (19,20), (11,10), (6,5), (16,16), (1,1), (10,9), (7,6), (21,23), (9,8), (8,7), (15,15), (2,2), (18,19), (14,14), (3,3), (20,22), (17,18), (13,13)]⟩,
  ⟨(359891/15360), [(5,4), (10,9), (6,5), (9,8), (7,6), (18,19), (15,15), (8,7), (1,1), (20,22), (14,14), (2,2), (17,18), (13,13), (3,3), (19,21), (21,24), (12,12), (16,17), (4,4), (11,11)]⟩,
  ⟨(919201/38400), [(9,8), (6,5), (20,22), (8,7), (7,6), (14,14), (1,1), (17,18), (13,13), (2,2), (19,21), (21,24), (16,17), (12,12), (3,3), (11,11), (4,4), (18,20), (10,10), (5,5), (15,16)]⟩
]
private theorem ramseyMidpoint31Paths2_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (919201/38400) (⟨0, by decide⟩ : Fin 22) (339603/20480)
      ramseyMidpoint31Paths2 = true := by decide +kernel

private def ramseyMidpoint31Paths3 : List (RamseyCell 22) := [
  ⟨(441097/17920), [(17,18), (21,24), (19,21), (13,13), (1,1), (16,17), (12,12), (2,2), (18,20), (11,11), (3,3), (20,23), (15,16), (10,10), (4,4), (9,9), (5,5), (8,8), (6,6), (7,7), (14,15)]⟩,
  ⟨(839337/33280), [(16,17), (12,12), (1,1), (18,20), (20,23), (15,16), (11,11), (2,2), (10,10), (3,3), (17,19), (9,9), (4,4), (14,15), (21,25), (8,8), (5,5), (19,22), (7,7), (6,6), (13,14)]⟩,
  ⟨(399179/15360), [(15,16), (11,11), (1,1), (21,25), (17,19), (10,10), (2,2), (19,22), (14,15), (9,9), (3,3), (8,8), (4,4), (7,7), (5,5), (6,6), (13,14), (16,18), (20,24), (18,21), (12,13)]⟩,
  ⟨(618583/23040), [(10,10), (1,1), (9,9), (16,18), (20,24), (18,21), (2,2), (13,14), (8,8), (3,3), (7,7), (4,4), (6,6), (5,5), (12,13), (15,17), (21,26), (17,20), (19,23), (11,12), (14,16)]⟩,
  ⟨(42115/1536), [(9,9), (13,14), (1,1), (21,26), (8,8), (2,2), (7,7), (15,17), (12,13), (3,3), (6,6), (19,23), (4,4), (5,5), (17,20), (11,12), (14,16), (20,25), (10,11), (16,19), (18,22)]⟩,
  ⟨(648049/23040), [(8,8), (15,17), (19,23), (17,20), (1,1), (12,13), (7,7), (2,2), (6,6), (3,3), (5,5), (4,4), (11,12), (14,16), (20,25), (16,19), (18,22), (10,11), (13,15), (21,27), (9,10)]⟩,
  ⟨(441419/15360), [(20,25), (7,7), (1,1), (6,6), (14,16), (11,12), (2,2), (5,5), (18,22), (3,3), (4,4), (16,19), (21,27), (10,11), (13,15), (19,24), (9,10), (15,18), (17,21), (8,9), (12,14)]⟩,
  ⟨(1131421/38400), [(21,27), (6,6), (1,1), (5,5), (2,2), (4,4), (3,3), (10,11), (13,15), (19,24), (15,18), (17,21), (9,10), (12,14), (20,26), (8,9), (7,8), (14,17), (18,23), (16,20), (11,13)]⟩,
  ⟨(695227/23040), [(5,5), (13,15), (10,11), (1,1), (4,4), (17,21), (2,2), (3,3), (15,18), (20,26), (9,10), (12,14), (18,23), (21,28), (8,9), (14,17), (16,20), (7,8), (11,13), (19,25), (6,7)]⟩,
  ⟨(240041/7680), [(3,3), (1,1), (2,2), (21,28), (18,23), (9,10), (12,14), (16,20), (14,17), (8,9), (19,25), (11,13), (7,8), (17,22), (13,16), (6,7), (20,27), (15,19), (10,12), (5,6), (4,5)]⟩,
  ⟨(898269/28160), [(2,2), (1,1), (8,9), (11,13), (20,27), (17,22), (13,16), (15,19), (7,8), (21,29), (10,12), (18,24), (6,7), (5,6), (12,15), (16,21), (14,18), (9,11), (19,26), (4,5), (3,4)]⟩,
  ⟨(754159/23040), [(1,1), (13,16), (18,24), (7,8), (10,12), (16,21), (19,26), (6,7), (12,15), (14,18), (5,6), (9,11), (20,28), (17,23), (4,5), (3,4), (11,14), (21,30), (8,10), (2,3), (15,20)]⟩
]
private theorem ramseyMidpoint31Paths3_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (754159/23040) (⟨0, by decide⟩ : Fin 22) (919201/38400)
      ramseyMidpoint31Paths3 = true := by decide +kernel

private def ramseyMidpoint31Paths4 : List (RamseyCell 22) := [
  ⟨33, [(7,8), (10,12), (16,21), (19,26), (12,15), (14,18), (6,7), (20,28), (9,11), (5,6), (17,23), (21,30), (4,5), (11,14), (15,20), (8,10), (3,4), (13,17), (18,25), (2,3), (1,2)]⟩
]
private theorem ramseyMidpoint31Paths4_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) 33 (⟨0, by decide⟩ : Fin 22) (754159/23040)
      ramseyMidpoint31Paths4 = true := by decide +kernel

private def ramseyMidpoint31Join0 := ramseyMidpoint31Paths0 ++ ramseyMidpoint31Paths1
private theorem ramseyMidpoint31Join0_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (339603/20480) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint31Join0 = true := ramseyCellCheck_append ramseyMidpoint31Paths0_checked ramseyMidpoint31Paths1_checked

private def ramseyMidpoint31Join1 := ramseyMidpoint31Paths2 ++ ramseyMidpoint31Paths3
private theorem ramseyMidpoint31Join1_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (754159/23040) (⟨0, by decide⟩ : Fin 22) (339603/20480)
      ramseyMidpoint31Join1 = true := ramseyCellCheck_append ramseyMidpoint31Paths2_checked ramseyMidpoint31Paths3_checked

private def ramseyMidpoint31Join2 := ramseyMidpoint31Join0 ++ ramseyMidpoint31Join1
private theorem ramseyMidpoint31Join2_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (754159/23040) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint31Join2 = true := ramseyCellCheck_append ramseyMidpoint31Join0_checked ramseyMidpoint31Join1_checked

private def ramseyMidpoint31Join3 := ramseyMidpoint31Join2 ++ ramseyMidpoint31Paths4
private theorem ramseyMidpoint31Join3_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint31Join3 = true := ramseyCellCheck_append ramseyMidpoint31Join2_checked ramseyMidpoint31Paths4_checked

private theorem ramseyMidpoint31 : ramseyMaxGap 33 22 (1637/2560) ≤ (10163/1280) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint31Join3_checked
  have h := ramseyBound_of_numericCover 33 (1637/2560) (10163/1280) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

private theorem ramseySlab31 :
    ∀ u ∈ Set.Icc ((4089/6400) : ℝ) (16/25), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (4089/6400) (16/25)
  convert ramseyMidpoint31 using 1 <;> norm_num

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨exactGap29, ?_⟩
  exact ramseyJoinSlabs ramseySlab0 (ramseyJoinSlabs ramseySlab1 (ramseyJoinSlabs ramseySlab2 (ramseyJoinSlabs ramseySlab3 (ramseyJoinSlabs ramseySlab4 (ramseyJoinSlabs ramseySlab5 (ramseyJoinSlabs ramseySlab6 (ramseyJoinSlabs ramseySlab7 (ramseyJoinSlabs ramseySlab8 (ramseyJoinSlabs ramseySlab9 (ramseyJoinSlabs ramseySlab10 (ramseyJoinSlabs ramseySlab11 (ramseyJoinSlabs ramseySlab12 (ramseyJoinSlabs ramseySlab13 (ramseyJoinSlabs ramseySlab14 (ramseyJoinSlabs ramseySlab15 (ramseyJoinSlabs ramseySlab16 (ramseyJoinSlabs ramseySlab17 (ramseyJoinSlabs ramseySlab18 (ramseyJoinSlabs ramseySlab19 (ramseyJoinSlabs ramseySlab20 (ramseyJoinSlabs ramseySlab21 (ramseyJoinSlabs ramseySlab22 (ramseyJoinSlabs ramseySlab23 (ramseyJoinSlabs ramseySlab24 (ramseyJoinSlabs ramseySlab25 (ramseyJoinSlabs ramseySlab26 (ramseyJoinSlabs ramseySlab27 (ramseyJoinSlabs ramseySlab28 (ramseyJoinSlabs ramseySlab29 (ramseyJoinSlabs ramseySlab30 (ramseySlab31)))))))))))))))))))))))))))))))
