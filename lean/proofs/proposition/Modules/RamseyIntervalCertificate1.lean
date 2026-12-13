import RamseyIntervalCore

private def ramseyMidpoint3Paths0 : List (RamseyCell 22) := [
  ⟨(9863/12800), [(18,4), (12,2), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(4907/3200), [(8,1), (7,1), (6,1), (5,1), (4,1), (2,1)]⟩,
  ⟨(29527/12800), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(39359/12800), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(49191/12800), [(12,3), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(59023/12800), [(5,1), (11,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(32887/6400), [(11,3), (15,5), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(37803/6400), [(4,1), (7,2), (14,5), (9,3), (2,1), (1,1)]⟩,
  ⟨(165711/25600), [(12,4), (19,8), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(20871/3200), [(19,8), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(48889/7040), [(7,2), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(23329/3200), [(15,6), (18,8), (8,3), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint3Paths0_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (23329/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint3Paths0 = true := by decide +kernel

private def ramseyMidpoint3Paths1 : List (RamseyCell 22) := [
  ⟨(75379/9600), [(13,5), (6,2), (8,3), (5,2), (1,1), (4,2)]⟩,
  ⟨(25787/3200), [(6,2), (14,6), (17,8), (7,3), (4,2)]⟩,
  ⟨(298521/35200), [(6,2), (8,3), (5,2), (7,3), (4,2)]⟩,
  ⟨(5649/640), [(14,6), (17,8), (21,11), (15,7), (13,6), (16,8), (6,3)]⟩,
  ⟨(90127/9600), [(10,4), (15,7), (13,6), (11,5), (4,2), (6,3)]⟩,
  ⟨(30703/3200), [(15,7), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(64567/6400), [(3,1), (5,2), (9,4), (14,7), (12,6), (10,5)]⟩,
  ⟨(33161/3200), [(11,5), (14,7), (4,2), (10,5), (19,11)]⟩,
  ⟨(69483/6400), [(5,2), (2,1), (4,2), (8,4), (13,7), (3,2)]⟩,
  ⟨(11639/1024), [(9,4), (18,10), (12,6), (19,11), (20,12), (21,13), (3,2)]⟩,
  ⟨(642077/54400), [(12,6), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(240727/19200), [(20,12), (16,9), (13,7), (6,3), (11,6), (9,5), (7,4)]⟩
]
private theorem ramseyMidpoint3Paths1_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (240727/19200) (⟨0, by decide⟩ : Fin 22) (23329/3200)
      ramseyMidpoint3Paths1 = true := by decide +kernel

private def ramseyMidpoint3Paths2 : List (RamseyCell 22) := [
  ⟨(725649/54400), [(8,4), (18,11), (19,12), (15,9), (12,7), (5,3), (10,6)]⟩,
  ⟨(404027/28800), [(11,6), (15,9), (16,10), (17,11), (18,12), (14,9)]⟩,
  ⟨(426149/28800), [(16,10), (17,11), (13,8), (10,6), (3,2), (8,5), (6,4)]⟩,
  ⟨(448271/28800), [(13,8), (20,14), (14,9), (15,10), (16,11), (12,8), (9,6)]⟩,
  ⟨(470393/28800), [(7,4), (15,10), (11,7), (8,5), (1,1), (6,4), (4,3)]⟩,
  ⟨(98503/5760), [(5,3), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(514637/28800), [(8,5), (13,9), (9,6), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(536759/28800), [(9,6), (16,12), (10,7), (11,8), (12,9), (8,6), (2,2)]⟩,
  ⟨(558881/28800), [(10,7), (11,8), (12,9), (4,3), (8,6), (2,2)]⟩,
  ⟨(521839/25600), [(3,2), (12,9), (13,10), (15,12), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(203101/9600), [(7,5), (8,6), (9,7), (5,4), (2,2), (12,10), (15,13)]⟩,
  ⟨(238421/10880), [(8,6), (9,7), (10,8), (5,4), (6,5), (7,6)]⟩
]
private theorem ramseyMidpoint3Paths2_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (238421/10880) (⟨0, by decide⟩ : Fin 22) (240727/19200)
      ramseyMidpoint3Paths2 = true := by decide +kernel

private def ramseyMidpoint3Paths3 : List (RamseyCell 22) := [
  ⟨(71869/3200), [(4,3), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(1388557/60800), [(4,3), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(74327/3200), [(4,3), (5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(1435259/60800), [(5,4), (1,1), (7,6), (8,7), (3,3), (4,4)]⟩,
  ⟨(259541/10880), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(621247/25600), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(1339491/54400), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(640911/25600), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(1381277/54400), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(26423/1024), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(1423063/54400), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(170167/6400), [(1,1), (2,2), (3,3), (13,13), (7,7)]⟩
]
private theorem ramseyMidpoint3Paths3_checked :
    ramseyCellCheck 33 (1229/3200) (2483/320) (170167/6400) (⟨0, by decide⟩ : Fin 22) (238421/10880)
      ramseyMidpoint3Paths3 = true := by decide +kernel

private def ramseyMidpoint3Paths4 : List (RamseyCell 22) := [
  ⟨(1464849/54400), [(1,1), (2,2), (13,13), (11,11), (17,18)]⟩,
  ⟨(175083/6400), [(1,1), (2,2), (12,12), (17,18), (16,17), (20,22)]⟩,
  ⟨(3563/128), [(1,1), (12,12), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(91129/3200), [(12,12), (11,11), (16,17), (15,16), (14,15), (13,14)]⟩,
  ⟨(557527/19200), [(2,2), (6,6), (14,15), (13,14), (12,13)]⟩,
  ⟨(383103/12800), [(8,8), (14,15), (13,14), (12,13), (11,12), (10,11)]⟩,
  ⟨(78587/2560), [(7,7), (13,14), (12,13), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(20087/640), [(12,13), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(102893/3200), [(11,12), (10,11), (9,10), (8,9), (7,8), (5,6)]⟩,
  ⟨(105351/3200), [(10,11), (9,10), (8,9), (7,8), (6,7), (4,5)]⟩,
  ⟨33, [(9,10), (8,9), (7,8), (6,7), (4,5)]⟩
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

theorem ramseySlab3 :
    ∀ u ∈ Set.Icc ((611/1600) : ℝ) (309/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (611/1600) (309/800)
  convert ramseyMidpoint3 using 1 <;> norm_num

private def ramseyMidpoint4Paths0 : List (RamseyCell 22) := [
  ⟨(18263/25600), [(18,4), (15,3), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(7619/5120), [(8,1), (7,1), (6,1), (5,1), (4,1), (2,1)]⟩,
  ⟨(57927/25600), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(77759/25600), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(14173/3840), [(12,3), (5,1), (4,1), (3,1), (7,2), (1,1)]⟩,
  ⟨(85739/19200), [(5,1), (11,3), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(64927/12800), [(8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(74843/12800), [(4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(328111/51200), [(12,4), (19,8), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(41231/6400), [(7,2), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(8981/1280), [(7,2), (9,3), (13,5), (18,8), (8,3), (1,1)]⟩,
  ⟨(46189/6400), [(9,3), (18,8), (8,3), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint4Paths0_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (46189/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint4Paths0 = true := by decide +kernel

private def ramseyMidpoint4Paths1 : List (RamseyCell 22) := [
  ⟨(49863/6400), [(9,3), (6,2), (8,3), (12,5), (17,8), (7,3)]⟩,
  ⟨(51147/6400), [(6,2), (8,3), (17,8), (7,3), (4,2)]⟩,
  ⟨(595271/70400), [(6,2), (8,3), (5,2), (7,3), (4,2)]⟩,
  ⟨(11221/1280), [(12,5), (21,11), (15,7), (13,6), (16,8), (6,3)]⟩,
  ⟨(18935/2048), [(10,4), (15,7), (5,2), (7,3), (4,2), (14,7)]⟩,
  ⟨(61063/6400), [(15,7), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(513039/51200), [(3,1), (5,2), (9,4), (14,7), (1,1), (10,5)]⟩,
  ⟨(66021/6400), [(13,6), (11,5), (14,7), (4,2), (8,4), (3,2)]⟩,
  ⟨(552703/51200), [(5,2), (2,1), (4,2), (8,4), (13,7)]⟩,
  ⟨(23159/2048), [(5,2), (18,10), (19,11), (20,12), (21,13), (3,2)]⟩,
  ⟨(75937/6400), [(12,6), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(79793/6400), [(2,1), (6,3), (11,6), (9,5), (7,4)]⟩
]
private theorem ramseyMidpoint4Paths1_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (79793/6400) (⟨0, by decide⟩ : Fin 22) (46189/6400)
      ramseyMidpoint4Paths1 = true := by decide +kernel

private def ramseyMidpoint4Paths2 : List (RamseyCell 22) := [
  ⟨(595331/44800), [(8,4), (18,11), (19,12), (20,13), (12,7), (5,3), (10,6)]⟩,
  ⟨(268159/19200), [(11,6), (15,9), (16,10), (17,11), (18,12), (14,9)]⟩,
  ⟨(283033/19200), [(16,10), (17,11), (13,8), (10,6), (3,2), (8,5), (6,4)]⟩,
  ⟨(297907/19200), [(13,8), (14,9), (15,10), (16,11), (12,8), (9,6)]⟩,
  ⟨(312781/19200), [(10,6), (15,10), (11,7), (8,5), (1,1), (6,4), (4,3)]⟩,
  ⟨(65531/3840), [(11,7), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(342529/19200), [(8,5), (13,9), (9,6), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(357403/19200), [(9,6), (10,7), (11,8), (12,9), (8,6), (2,2)]⟩,
  ⟨(372277/19200), [(10,7), (11,8), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(130179/6400), [(3,2), (7,5), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(135137/6400), [(7,5), (8,6), (9,7), (5,4), (2,2), (12,10), (15,13)]⟩,
  ⟨(475211/21760), [(8,6), (9,7), (1,1), (5,4), (6,5), (7,6)]⟩
]
private theorem ramseyMidpoint4Paths2_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (475211/21760) (⟨0, by decide⟩ : Fin 22) (79793/6400)
      ramseyMidpoint4Paths2 = true := by decide +kernel

private def ramseyMidpoint4Paths3 : List (RamseyCell 22) := [
  ⟨(1861447/83200), [(4,3), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(2768707/121600), [(4,3), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(1925901/83200), [(4,3), (5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(2862909/121600), [(5,4), (1,1), (7,6), (8,7), (3,3), (4,4)]⟩,
  ⟨(517451/21760), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(1238847/51200), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(2671541/108800), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(1278511/51200), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(2755827/108800), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(52727/2048), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(2840113/108800), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(339487/12800), [(1,1), (2,2), (3,3), (13,13), (7,7)]⟩
]
private theorem ramseyMidpoint4Paths3_checked :
    ramseyCellCheck 33 (2479/6400) (5043/640) (339487/12800) (⟨0, by decide⟩ : Fin 22) (475211/21760)
      ramseyMidpoint4Paths3 = true := by decide +kernel

private def ramseyMidpoint4Paths4 : List (RamseyCell 22) := [
  ⟨(2924399/108800), [(1,1), (2,2), (13,13), (18,19), (17,18)]⟩,
  ⟨(349403/12800), [(1,1), (2,2), (4,4), (8,8), (16,17), (20,22)]⟩,
  ⟨(177869/6400), [(1,1), (12,12), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(2377079/83200), [(12,12), (11,11), (16,17), (15,16), (14,15), (13,14)]⟩,
  ⟨(1503103/51200), [(10,10), (15,16), (14,15), (13,14), (12,13), (11,12)]⟩,
  ⟨(77533/2560), [(3,3), (13,14), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(397581/12800), [(13,14), (12,13), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(407497/12800), [(11,12), (10,11), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(417413/12800), [(10,11), (9,10), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨33, [(13,15), (8,9), (15,18), (6,7), (4,5)]⟩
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

theorem ramseySlab4 :
    ∀ u ∈ Set.Icc ((309/800) : ℝ) (1243/3200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (309/800) (1243/3200)
  convert ramseyMidpoint4 using 1 <;> norm_num

private def ramseyMidpoint5Paths0 : List (RamseyCell 22) := [
  ⟨(17031/25600), [(18,4), (15,3), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(1479/1024), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(56919/25600), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(76863/25600), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(2801/768), [(12,3), (5,1), (4,1), (3,1), (7,2), (1,1)]⟩,
  ⟨(220047/51200), [(5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(64311/12800), [(8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(285759/51200), [(4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(429039/70400), [(7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(40839/6400), [(19,8), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(44583/6400), [(7,2), (9,3), (13,5), (18,8), (8,3), (1,1)]⟩,
  ⟨(1833/256), [(9,3), (18,8), (8,3), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint5Paths0_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (1833/256) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint5Paths0 = true := by decide +kernel

private def ramseyMidpoint5Paths1 : List (RamseyCell 22) := [
  ⟨(49569/6400), [(9,3), (6,2), (8,3), (12,5), (17,8), (7,3)]⟩,
  ⟨(50811/6400), [(6,2), (8,3), (17,8), (7,3), (4,2)]⟩,
  ⟨(160667/19200), [(6,2), (8,3), (5,2), (7,3), (4,2)]⟩,
  ⟨(55797/6400), [(14,6), (17,8), (21,11), (15,7), (13,6), (16,8), (6,3)]⟩,
  ⟨(7025/768), [(10,4), (15,7), (5,2), (7,3), (4,2), (14,7)]⟩,
  ⟨(60783/6400), [(15,7), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(190583/19200), [(3,1), (5,2), (9,4), (14,7), (4,2), (6,3)]⟩,
  ⟨(65769/6400), [(13,6), (11,5), (14,7), (4,2), (8,4), (3,2)]⟩,
  ⟨(550911/51200), [(5,2), (2,1), (4,2), (8,4), (13,7)]⟩,
  ⟨(216109/19200), [(5,2), (18,10), (19,11), (20,12), (21,13), (3,2)]⟩,
  ⟨(75741/6400), [(12,6), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(237277/19200), [(2,1), (6,3), (11,6), (1,1), (3,2)]⟩
]
private theorem ramseyMidpoint5Paths1_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (237277/19200) (⟨0, by decide⟩ : Fin 22) (1833/256)
      ramseyMidpoint5Paths1 = true := by decide +kernel

private def ramseyMidpoint5Paths2 : List (RamseyCell 22) := [
  ⟨(50447/3840), [(17,10), (18,11), (19,12), (15,9), (12,7), (16,10), (10,6)]⟩,
  ⟨(267193/19200), [(11,6), (15,9), (16,10), (17,11), (18,12), (14,9)]⟩,
  ⟨(1222569/83200), [(16,10), (17,11), (13,8), (10,6), (14,9), (8,5), (6,4)]⟩,
  ⟨(297109/19200), [(13,8), (14,9), (15,10), (16,11), (12,8), (6,4)]⟩,
  ⟨(312067/19200), [(10,6), (15,10), (11,7), (8,5), (12,8), (6,4), (4,3)]⟩,
  ⟨(13081/768), [(11,7), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(341983/19200), [(8,5), (13,9), (9,6), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(356941/19200), [(9,6), (10,7), (11,8), (12,9), (8,6), (2,2)]⟩,
  ⟨(371899/19200), [(10,7), (11,8), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(129941/6400), [(3,2), (7,5), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(1757859/83200), [(7,5), (8,6), (9,7), (10,8), (11,9), (12,10), (15,13), (3,3)]⟩,
  ⟨(1822677/83200), [(8,6), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩
]
private theorem ramseyMidpoint5Paths2_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (1822677/83200) (⟨0, by decide⟩ : Fin 22) (237277/19200)
      ramseyMidpoint5Paths2 = true := by decide +kernel

private def ramseyMidpoint5Paths3 : List (RamseyCell 22) := [
  ⟨(1014987/44800), [(4,3), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(442267/19200), [(4,3), (5,4), (6,5), (2,2), (8,7), (9,8)]⟩,
  ⟨(2857323/121600), [(5,4), (6,5), (7,6), (8,7), (3,3), (4,4)]⟩,
  ⟨(516261/21760), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(1236159/51200), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(2666067/108800), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(1276047/51200), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(2750829/108800), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(263187/10240), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(2835591/108800), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(338871/12800), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(2920353/108800), [(1,1), (2,2), (13,13), (18,19), (17,18)]⟩
]
private theorem ramseyMidpoint5Paths3_checked :
    ramseyCellCheck 33 (2493/6400) (5043/640) (2920353/108800) (⟨0, by decide⟩ : Fin 22) (1822677/83200)
      ramseyMidpoint5Paths3 = true := by decide +kernel

private def ramseyMidpoint5Paths4 : List (RamseyCell 22) := [
  ⟨(1395711/51200), [(1,1), (2,2), (4,4), (7,7), (16,17)]⟩,
  ⟨(177603/6400), [(1,1), (12,12), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(2374713/83200), [(12,12), (11,11), (16,17), (15,16), (14,15), (13,14)]⟩,
  ⟨(2071977/70400), [(10,10), (15,16), (14,15), (13,14), (12,13), (11,12)]⟩,
  ⟨(504219/16640), [(14,15), (13,14), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(199463/6400), [(5,5), (12,13), (11,12), (10,11), (14,16), (8,9), (7,8)]⟩,
  ⟨(204813/6400), [(11,12), (10,11), (9,10), (13,15), (7,8), (5,6)]⟩,
  ⟨(210327/6400), [(10,11), (9,10), (8,9), (7,8), (6,7), (4,5)]⟩,
  ⟨33, [(9,10), (8,9), (15,18), (6,7), (4,5)]⟩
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

theorem ramseySlab5 :
    ∀ u ∈ Set.Icc ((1243/3200) : ℝ) (25/64), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1243/3200) (25/64)
  convert ramseyMidpoint5 using 1 <;> norm_num

private def ramseyMidpoint6Paths0 : List (RamseyCell 22) := [
  ⟨(15799/25600), [(9,1), (8,1), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(7171/5120), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(55911/25600), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(75967/25600), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(13837/3840), [(12,3), (5,1), (4,1), (3,1), (7,2), (1,1)]⟩,
  ⟨(217583/51200), [(5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(12739/2560), [(8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(283071/51200), [(4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(739737/121600), [(10,3), (14,5), (19,8), (9,3), (2,1), (1,1)]⟩,
  ⟨(40447/6400), [(19,8), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(44261/6400), [(7,2), (9,3), (13,5), (18,8), (8,3), (1,1)]⟩,
  ⟨(45461/6400), [(9,3), (18,8), (8,3), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint6Paths0_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (45461/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint6Paths0 = true := by decide +kernel

private def ramseyMidpoint6Paths1 : List (RamseyCell 22) := [
  ⟨(1971/256), [(9,3), (6,2), (8,3), (12,5), (17,8), (7,3)]⟩,
  ⟨(2019/256), [(6,2), (8,3), (17,8), (7,3), (4,2)]⟩,
  ⟨(54289/6400), [(6,2), (8,3), (5,2), (7,3), (4,2)]⟩,
  ⟨(55489/6400), [(14,6), (10,4), (5,2), (7,3), (16,8), (6,3)]⟩,
  ⟨(59303/6400), [(10,4), (15,7), (5,2), (7,3), (4,2), (6,3)]⟩,
  ⟨(60503/6400), [(15,7), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(64317/6400), [(3,1), (5,2), (9,4), (14,7), (12,6), (10,5)]⟩,
  ⟨(65517/6400), [(5,2), (14,7), (4,2), (8,4), (3,2)]⟩,
  ⟨(1182193/108800), [(5,2), (2,1), (4,2), (8,4), (13,7), (3,2)]⟩,
  ⟨(221101/19200), [(18,10), (19,11), (20,12), (21,13), (17,10), (3,2)]⟩,
  ⟨(230143/19200), [(12,6), (20,12), (2,1), (6,3), (1,1), (3,2)]⟩,
  ⟨(1352669/108800), [(10,5), (8,4), (11,6), (1,1), (3,2)]⟩
]
private theorem ramseyMidpoint6Paths1_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (1352669/108800) (⟨0, by decide⟩ : Fin 22) (45461/6400)
      ramseyMidpoint6Paths1 = true := by decide +kernel

private def ramseyMidpoint6Paths2 : List (RamseyCell 22) := [
  ⟨(1437907/108800), [(8,4), (18,11), (19,12), (15,9), (12,7), (5,3), (10,6)]⟩,
  ⟨(266227/19200), [(11,6), (15,9), (16,10), (17,11), (18,12), (14,9)]⟩,
  ⟨(1217291/83200), [(16,10), (17,11), (13,8), (10,6), (14,9), (8,5), (6,4)]⟩,
  ⟨(296311/19200), [(13,8), (14,9), (15,10), (16,11), (12,8), (6,4)]⟩,
  ⟨(311353/19200), [(10,6), (15,10), (11,7), (8,5), (12,8), (6,4), (4,3)]⟩,
  ⟨(65279/3840), [(11,7), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(341437/19200), [(8,5), (13,9), (9,6), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(118713/6400), [(9,6), (10,7), (11,8), (12,9), (8,6), (2,2)]⟩,
  ⟨(371521/19200), [(10,7), (11,8), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(129703/6400), [(3,2), (7,5), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(1754401/83200), [(7,5), (8,6), (9,7), (10,8), (11,9), (6,5), (3,3)]⟩,
  ⟨(1819583/83200), [(8,6), (9,7), (10,8), (5,4), (6,5), (7,6)]⟩
]
private theorem ramseyMidpoint6Paths2_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (1819583/83200) (⟨0, by decide⟩ : Fin 22) (1352669/108800)
      ramseyMidpoint6Paths2 = true := by decide +kernel

private def ramseyMidpoint6Paths3 : List (RamseyCell 22) := [
  ⟨(1012243/44800), [(4,3), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(441343/19200), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(2851737/121600), [(5,4), (6,5), (7,6), (9,8), (12,11)]⟩,
  ⟨(515071/21760), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(1233471/51200), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(2660593/108800), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(1273583/51200), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(2745831/108800), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(262739/10240), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(2831069/108800), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(67651/2560), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(2916307/108800), [(1,1), (2,2), (13,13), (18,19), (17,18)]⟩
]
private theorem ramseyMidpoint6Paths3_checked :
    ramseyCellCheck 33 (2507/6400) (5043/640) (2916307/108800) (⟨0, by decide⟩ : Fin 22) (1819583/83200)
      ramseyMidpoint6Paths3 = true := by decide +kernel

private def ramseyMidpoint6Paths4 : List (RamseyCell 22) := [
  ⟨(1393919/51200), [(1,1), (2,2), (12,12), (9,9), (16,17)]⟩,
  ⟨(177337/6400), [(1,1), (12,12), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(2372347/83200), [(12,12), (11,11), (16,17), (15,16), (14,15), (13,14)]⟩,
  ⟨(2070283/70400), [(10,10), (15,16), (14,15), (13,14), (12,13), (11,12)]⟩,
  ⟨(503673/16640), [(14,15), (13,14), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(199141/6400), [(5,5), (12,13), (11,12), (10,11), (14,16), (8,9), (7,8)]⟩,
  ⟨(204393/6400), [(11,12), (10,11), (9,10), (13,15), (7,8), (6,7)]⟩,
  ⟨(209963/6400), [(10,11), (9,10), (8,9), (7,8), (6,7), (4,5)]⟩,
  ⟨33, [(9,10), (8,9), (7,8), (6,7), (4,5)]⟩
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

theorem ramseySlab6 :
    ∀ u ∈ Set.Icc ((25/64) : ℝ) (1257/3200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (25/64) (1257/3200)
  convert ramseyMidpoint6 using 1 <;> norm_num
