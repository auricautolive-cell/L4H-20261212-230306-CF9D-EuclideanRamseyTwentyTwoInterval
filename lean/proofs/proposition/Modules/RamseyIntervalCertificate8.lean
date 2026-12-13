import RamseyIntervalCore

private def ramseyMidpoint31Paths0 : List (RamseyCell 22) := [
  ⟨(27277/43520), [(12,3), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(56099/43520), [(6,1), (9,2), (11,3), (5,1), (4,1), (3,1), (7,2)]⟩,
  ⟨(84921/43520), [(11,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(111757/43520), [(5,1), (8,2), (10,3), (4,1), (3,1), (2,1)]⟩,
  ⟨(140579/43520), [(8,2), (10,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(33483/8704), [(15,6), (21,11), (7,2), (9,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(196237/43520), [(7,2), (9,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(67163/12800), [(11,4), (14,6), (20,11), (15,7), (8,3), (2,1), (1,1)]⟩,
  ⟨(141169/23040), [(4,1), (15,7), (16,8), (17,9), (18,10), (11,5), (1,1)]⟩,
  ⟨(138547/20480), [(10,4), (17,9), (19,11), (14,7), (2,1), (9,4), (1,1)]⟩,
  ⟨(41727/5632), [(3,1), (11,5), (9,4), (12,6), (1,1), (4,2)]⟩,
  ⟨(145417/17920), [(11,5), (15,8), (16,9), (18,11), (13,7), (1,1), (8,4)]⟩
]
private theorem ramseyMidpoint31Paths0_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (145417/17920) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint31Paths0 = true := by decide +kernel

private def ramseyMidpoint31Paths1 : List (RamseyCell 22) := [
  ⟨(116273/12800), [(9,4), (7,3), (13,7), (14,8), (15,9), (16,10), (18,12)]⟩,
  ⟨(100547/10240), [(13,7), (10,5), (2,1), (4,2), (1,1), (12,7), (9,5), (3,2)]⟩,
  ⟨(38979/3584), [(15,9), (17,11), (11,6), (8,4), (6,3), (12,7), (13,8), (14,9), (10,6)]⟩,
  ⟨(149013/12800), [(8,4), (12,7), (13,8), (14,9), (16,11), (1,1), (3,2)]⟩,
  ⟨(93677/7680), [(6,3), (16,11), (10,6), (11,7), (8,5)]⟩,
  ⟨(165383/12800), [(2,1), (10,6), (11,7), (12,8), (19,15), (15,11)]⟩,
  ⟨(103499/7680), [(21,17), (20,16), (19,15), (5,3), (15,11), (9,6), (6,4)]⟩,
  ⟨(287219/20480), [(7,4), (13,9), (5,3), (1,1), (9,6), (10,7)]⟩,
  ⟨(263649/17920), [(13,9), (14,10), (8,5), (5,3), (9,6), (6,4), (11,8), (4,3)]⟩,
  ⟨(313411/20480), [(8,5), (5,3), (3,2), (6,4), (12,9), (7,5)]⟩,
  ⟨(286567/17920), [(5,3), (10,7), (11,8), (13,10), (7,5), (4,3), (8,6)]⟩,
  ⟨(339603/20480), [(5,3), (11,8), (6,4), (1,1), (7,5), (4,3), (2,2)]⟩
]
private theorem ramseyMidpoint31Paths1_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (339603/20480) (⟨0, by decide⟩ : Fin 22) (145417/17920)
      ramseyMidpoint31Paths1 = true := by decide +kernel

private def ramseyMidpoint31Paths2 : List (RamseyCell 22) := [
  ⟨(61897/3584), [(12,9), (6,4), (3,2), (7,5), (4,3), (9,7), (2,2)]⟩,
  ⟨(73159/4096), [(6,4), (3,2), (1,1), (4,3), (10,8), (5,4)]⟩,
  ⟨(988009/53760), [(3,2), (8,6), (10,8), (5,4), (2,2)]⟩,
  ⟨(387747/20480), [(7,5), (8,6), (12,10), (21,21), (5,4), (2,2)]⟩,
  ⟨(353021/17920), [(3,2), (10,8), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(413939/20480), [(11,9), (20,20), (4,3), (5,4), (6,5), (7,6)]⟩,
  ⟨(537063/25600), [(4,3), (5,4), (6,5), (2,2), (9,8), (3,3)]⟩,
  ⟨(440131/20480), [(4,3), (5,4), (6,5), (10,9), (19,20), (3,3)]⟩,
  ⟨(340247/15360), [(4,3), (13,12), (12,11), (10,9), (21,23), (15,15), (3,3)]⟩,
  ⟨(870091/38400), [(12,11), (10,9), (15,15), (2,2), (3,3)]⟩,
  ⟨(359891/15360), [(10,9), (18,19), (20,22), (14,14), (2,2), (3,3), (4,4)]⟩,
  ⟨(919201/38400), [(9,8), (14,14), (1,1), (2,2), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint31Paths2_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (919201/38400) (⟨0, by decide⟩ : Fin 22) (339603/20480)
      ramseyMidpoint31Paths2 = true := by decide +kernel

private def ramseyMidpoint31Paths3 : List (RamseyCell 22) := [
  ⟨(441097/17920), [(21,24), (13,13), (1,1), (2,2), (3,3), (5,5)]⟩,
  ⟨(839337/33280), [(1,1), (11,11), (10,10), (8,8), (13,14)]⟩,
  ⟨(399179/15360), [(1,1), (10,10), (9,9), (13,14), (18,21), (12,13)]⟩,
  ⟨(618583/23040), [(1,1), (2,2), (7,7), (12,13), (15,17), (17,20), (11,12), (14,16)]⟩,
  ⟨(42115/1536), [(1,1), (7,7), (17,20), (11,12), (10,11), (18,22)]⟩,
  ⟨(648049/23040), [(1,1), (6,6), (11,12), (16,19), (10,11), (9,10)]⟩,
  ⟨(441419/15360), [(20,25), (18,22), (21,27), (10,11), (9,10), (8,9)]⟩,
  ⟨(1131421/38400), [(5,5), (10,11), (15,18), (9,10), (8,9), (7,8)]⟩,
  ⟨(695227/23040), [(17,21), (20,26), (9,10), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(240041/7680), [(9,10), (14,17), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(898269/28160), [(8,9), (13,16), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(754159/23040), [(13,16), (18,24), (7,8), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint31Paths3_checked :
    ramseyCellCheck 33 (1637/2560) (10163/1280) (754159/23040) (⟨0, by decide⟩ : Fin 22) (919201/38400)
      ramseyMidpoint31Paths3 = true := by decide +kernel

private def ramseyMidpoint31Paths4 : List (RamseyCell 22) := [
  ⟨33, [(10,12), (6,7), (5,6), (4,5), (8,10)]⟩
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

theorem ramseySlab31 :
    ∀ u ∈ Set.Icc ((4089/6400) : ℝ) (16/25), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (4089/6400) (16/25)
  convert ramseyMidpoint31 using 1 <;> norm_num
