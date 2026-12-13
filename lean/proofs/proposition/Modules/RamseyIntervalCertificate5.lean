import RamseyIntervalCore

private def ramseyMidpoint19Paths0 : List (RamseyCell 22) := [
  ⟨(757/2080), [(7,1), (10,2), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(653/800), [(13,3), (10,2), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(247/192), [(10,2), (6,1), (14,4), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(1523/800), [(12,3), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(2279/960), [(9,2), (5,1), (13,4), (4,1), (3,1), (2,1)]⟩,
  ⟨(3209/1120), [(9,2), (11,3), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(3323/960), [(5,1), (8,2), (4,1), (12,4), (3,1), (2,1), (1,1)]⟩,
  ⟨(3263/800), [(8,2), (10,3), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(4367/960), [(10,3), (4,1), (7,2), (3,1), (11,4), (2,1), (1,1)]⟩,
  ⟨(4133/800), [(4,1), (7,2), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(5411/960), [(7,2), (9,3), (3,1), (6,2), (2,1), (10,4), (1,1)]⟩,
  ⟨(16951/2720), [(11,4), (17,8), (14,6), (6,2), (8,3), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint19Paths0_checked :
    ramseyCellCheck 33 (87/160) (563/80) (16951/2720) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint19Paths0 = true := by decide +kernel

private def ramseyMidpoint19Paths1 : List (RamseyCell 22) := [
  ⟨(1291/192), [(14,6), (18,9), (6,2), (8,3), (2,1), (5,2), (1,1), (9,4)]⟩,
  ⟨(19909/2720), [(12,5), (10,4), (16,8), (13,6), (5,2), (7,3), (4,2)]⟩,
  ⟨(7559/960), [(10,4), (13,6), (17,9), (18,10), (19,11), (20,12), (12,6), (6,3)]⟩,
  ⟨(8051/960), [(17,9), (18,10), (19,11), (21,13), (12,6), (4,2), (10,5)]⟩,
  ⟨(8603/960), [(11,5), (9,4), (12,6), (16,9), (17,10), (18,11), (19,12)]⟩,
  ⟨(1819/192), [(3,1), (5,2), (16,9), (17,10), (18,11), (20,13), (11,6)]⟩,
  ⟨(9647/960), [(16,9), (17,10), (18,11), (10,5), (8,4), (11,6), (15,9), (3,2)]⟩,
  ⟨(10139/960), [(17,10), (19,12), (10,5), (2,1), (4,2), (15,9), (16,10), (12,7)]⟩,
  ⟨(10691/960), [(10,5), (14,8), (15,9), (16,10), (17,11), (9,5), (3,2)]⟩,
  ⟨(9413/800), [(14,8), (15,9), (16,10), (18,12), (9,5), (13,8), (10,6)]⟩,
  ⟨(2347/192), [(8,4), (6,3), (9,5), (13,8), (14,9), (15,10), (16,11)]⟩,
  ⟨(22807/1760), [(2,1), (13,8), (14,9), (7,4), (5,3), (11,7), (8,5)]⟩
]
private theorem ramseyMidpoint19Paths1_checked :
    ramseyCellCheck 33 (87/160) (563/80) (22807/1760) (⟨0, by decide⟩ : Fin 22) (16951/2720)
      ramseyMidpoint19Paths1 = true := by decide +kernel

private def ramseyMidpoint19Paths2 : List (RamseyCell 22) := [
  ⟨(27913/2080), [(9,5), (14,9), (15,10), (7,4), (5,3), (8,5), (12,8), (13,9)]⟩,
  ⟨(15797/1120), [(15,10), (10,6), (7,4), (11,7), (5,3), (12,8), (13,9), (6,4)]⟩,
  ⟨(16363/1120), [(7,4), (11,7), (12,8), (13,9), (14,10), (17,13), (10,7)]⟩,
  ⟨(19427/1280), [(11,7), (12,8), (5,3), (14,10), (1,1), (6,4), (10,7), (4,3)]⟩,
  ⟨(17581/1120), [(20,16), (13,9), (16,12), (9,6), (6,4), (10,7), (11,8), (4,3)]⟩,
  ⟨(20819/1280), [(5,3), (9,6), (10,7), (11,8), (4,3), (13,10)]⟩,
  ⟨(29539/1760), [(5,3), (9,6), (10,7), (11,8), (12,9), (15,12), (8,6)]⟩,
  ⟨(22211/1280), [(9,6), (10,7), (3,2), (12,9), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(36961/2080), [(10,7), (11,8), (13,10), (7,5), (21,19), (8,6), (9,7)]⟩,
  ⟨(20471/1120), [(12,9), (3,2), (7,5), (1,1), (8,6), (9,7), (2,2)]⟩,
  ⟨(45091/2400), [(3,2), (7,5), (8,6), (9,7), (10,8), (2,2)]⟩,
  ⟨(33367/1760), [(7,5), (8,6), (4,3), (10,8), (2,2), (6,5)]⟩
]
private theorem ramseyMidpoint19Paths2_checked :
    ramseyCellCheck 33 (87/160) (563/80) (33367/1760) (⟨0, by decide⟩ : Fin 22) (22807/1760)
      ramseyMidpoint19Paths2 = true := by decide +kernel

private def ramseyMidpoint19Paths3 : List (RamseyCell 22) := [
  ⟨(59479/3040), [(7,5), (8,6), (4,3), (10,8), (5,4), (2,2), (6,5)]⟩,
  ⟨(35281/1760), [(8,6), (9,7), (12,10), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(3943/192), [(15,13), (11,9), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(7439/352), [(11,9), (4,3), (1,1), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(5527/256), [(4,3), (17,16), (16,15), (15,14), (14,13), (10,9)]⟩,
  ⟨(9203/416), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(25343/1120), [(4,3), (15,14), (14,13), (13,12), (11,10), (17,17), (3,3)]⟩,
  ⟨(55531/2400), [(5,4), (6,5), (10,9), (20,21), (16,16), (3,3), (4,4)]⟩,
  ⟨(26561/1120), [(6,5), (9,8), (16,16), (19,20), (15,15), (3,3), (4,4)]⟩,
  ⟨(58141/2400), [(9,8), (19,20), (15,15), (2,2), (3,3), (4,4)]⟩,
  ⟨(31667/1280), [(8,7), (15,15), (18,19), (14,14), (13,13), (12,12), (5,5)]⟩,
  ⟨(60751/2400), [(18,19), (14,14), (1,1), (2,2), (3,3), (4,4), (6,6)]⟩
]
private theorem ramseyMidpoint19Paths3_checked :
    ramseyCellCheck 33 (87/160) (563/80) (60751/2400) (⟨0, by decide⟩ : Fin 22) (33367/1760)
      ramseyMidpoint19Paths3 = true := by decide +kernel

private def ramseyMidpoint19Paths4 : List (RamseyCell 22) := [
  ⟨(45379/1760), [(17,18), (13,13), (12,12), (11,11), (10,10), (7,7), (14,15)]⟩,
  ⟨(42143/1600), [(1,1), (11,11), (10,10), (9,9), (14,15), (17,19), (13,14)]⟩,
  ⟨(9353/352), [(1,1), (2,2), (3,3), (17,19), (13,14), (21,25)]⟩,
  ⟨(82573/3040), [(11,11), (10,10), (9,9), (17,19), (19,22), (16,18), (12,13), (18,21)]⟩,
  ⟨(48679/1760), [(10,10), (9,9), (7,7), (16,18), (12,13), (18,21), (11,12)]⟩,
  ⟨(85879/3040), [(9,9), (8,8), (16,18), (18,21), (15,17), (11,12), (10,11)]⟩,
  ⟨(9239/320), [(8,8), (6,6), (15,17), (11,12), (19,23), (10,11), (9,10)]⟩,
  ⟨(23573/800), [(15,17), (17,20), (14,16), (10,11), (9,10), (8,9)]⟩,
  ⟨(9587/320), [(5,5), (14,16), (10,11), (18,22), (9,10), (8,9), (7,8)]⟩,
  ⟨(24443/800), [(5,5), (16,19), (13,15), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(29783/960), [(13,15), (9,10), (17,21), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(25313/800), [(15,18), (12,14), (8,9), (7,8), (6,7), (5,6)]⟩
]
private theorem ramseyMidpoint19Paths4_checked :
    ramseyCellCheck 33 (87/160) (563/80) (25313/800) (⟨0, by decide⟩ : Fin 22) (60751/2400)
      ramseyMidpoint19Paths4 = true := by decide +kernel

private def ramseyMidpoint19Paths5 : List (RamseyCell 22) := [
  ⟨(30827/960), [(12,14), (8,9), (16,20), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(26183/800), [(14,17), (11,13), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(19,25), (13,16), (6,7), (5,6), (9,11), (3,4)]⟩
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

theorem ramseySlab19 :
    ∀ u ∈ Set.Icc ((107/200) : ℝ) (221/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (107/200) (221/400)
  convert ramseyMidpoint19 using 1 <;> norm_num

private def ramseyMidpoint20Paths0 : List (RamseyCell 22) := [
  ⟨(2991/6400), [(15,4), (10,2), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(1647/1600), [(10,2), (6,1), (14,4), (5,1), (4,1), (8,2), (2,1)]⟩,
  ⟨(11431/7200), [(6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(9547/4800), [(9,2), (5,1), (11,3), (4,1), (3,1), (2,1)]⟩,
  ⟨(2089/800), [(9,2), (11,3), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(47017/15200), [(5,1), (8,2), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(2987/800), [(8,2), (10,3), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(64079/15200), [(10,3), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(73417/15200), [(18,8), (15,6), (7,2), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(81141/15200), [(7,2), (9,3), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(32983/5600), [(11,4), (17,8), (14,6), (6,2), (8,3), (5,2), (1,1)]⟩,
  ⟨(30559/4800), [(14,6), (18,9), (6,2), (8,3), (2,1), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint20Paths0_checked :
    ramseyCellCheck 33 (449/800) (563/80) (30559/4800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint20Paths0 = true := by decide +kernel

private def ramseyMidpoint20Paths1 : List (RamseyCell 22) := [
  ⟨(39269/5600), [(19,10), (12,5), (21,12), (16,8), (13,6), (5,2), (7,3), (4,2)]⟩,
  ⟨(35947/4800), [(10,4), (13,6), (17,9), (5,2), (7,3), (1,1), (4,2)]⟩,
  ⟨(44927/5600), [(6,2), (17,9), (18,10), (11,5), (9,4), (15,8), (1,1), (4,2), (10,5)]⟩,
  ⟨(54623/6400), [(3,1), (11,5), (9,4), (12,6), (16,9), (4,2), (6,3)]⟩,
  ⟨(150821/16800), [(11,5), (15,8), (9,4), (16,9), (17,10), (13,7), (19,12), (21,14)]⟩,
  ⟨(23053/2400), [(9,4), (16,9), (17,10), (18,11), (21,14), (14,8), (11,6), (15,9)]⟩,
  ⟨(152617/15200), [(17,10), (19,12), (10,5), (14,8), (6,3), (15,9), (16,10), (3,2)]⟩,
  ⟨(335/32), [(5,2), (10,5), (14,8), (15,9), (16,10), (17,11), (3,2)]⟩,
  ⟨(26251/2400), [(10,5), (14,8), (15,9), (16,10), (17,11), (9,5), (3,2)]⟩,
  ⟨(9273/800), [(15,9), (16,10), (21,15), (12,7), (9,5), (1,1), (3,2)]⟩,
  ⟨(5789/480), [(8,4), (6,3), (9,5), (13,8), (14,9), (15,10), (16,11)]⟩,
  ⟨(71627/5600), [(12,7), (13,8), (14,9), (7,4), (5,3), (11,7), (8,5)]⟩
]
private theorem ramseyMidpoint20Paths1_checked :
    ramseyCellCheck 33 (449/800) (563/80) (71627/5600) (⟨0, by decide⟩ : Fin 22) (30559/4800)
      ramseyMidpoint20Paths1 = true := by decide +kernel

private def ramseyMidpoint20Paths2 : List (RamseyCell 22) := [
  ⟨(31639/2400), [(2,1), (15,10), (7,4), (5,3), (8,5), (12,8), (13,9)]⟩,
  ⟨(33397/2400), [(4,2), (10,6), (7,4), (11,7), (12,8), (13,9), (9,6)]⟩,
  ⟨(34333/2400), [(4,2), (7,4), (11,7), (12,8), (21,17), (14,10), (6,4)]⟩,
  ⟨(153157/10400), [(11,7), (12,8), (5,3), (3,2), (16,12), (6,4), (10,7)]⟩,
  ⟨(158727/10400), [(12,8), (13,9), (5,3), (3,2), (6,4), (10,7), (4,3)]⟩,
  ⟨(2519/160), [(14,10), (5,3), (9,6), (1,1), (10,7), (11,8), (4,3)]⟩,
  ⟨(117031/7200), [(5,3), (9,6), (10,7), (11,8), (12,9), (4,3), (2,2)]⟩,
  ⟨(13321/800), [(9,6), (10,7), (11,8), (17,14), (4,3), (2,2)]⟩,
  ⟨(179557/10400), [(5,3), (10,7), (3,2), (1,1), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(28327/1600), [(11,8), (3,2), (1,1), (4,3), (8,6), (9,7)]⟩,
  ⟨(14391/800), [(12,9), (3,2), (7,5), (4,3), (9,7), (2,2)]⟩,
  ⟨(26639/1440), [(3,2), (7,5), (8,6), (9,7), (10,8), (2,2)]⟩
]
private theorem ramseyMidpoint20Paths2_checked :
    ramseyCellCheck 33 (449/800) (563/80) (26639/1440) (⟨0, by decide⟩ : Fin 22) (71627/5600)
      ramseyMidpoint20Paths2 = true := by decide +kernel

private def ramseyMidpoint20Paths3 : List (RamseyCell 22) := [
  ⟨(105897/5600), [(19,17), (7,5), (8,6), (9,7), (11,9), (20,19), (6,5)]⟩,
  ⟨(46651/2400), [(18,16), (17,15), (16,14), (14,12), (5,4), (2,2), (6,5)]⟩,
  ⟨(47533/2400), [(8,6), (15,13), (13,11), (19,18), (5,4), (2,2), (6,5)]⟩,
  ⟨(5159/256), [(8,6), (10,8), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(182433/8800), [(10,8), (4,3), (1,1), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(136159/6400), [(18,17), (21,21), (17,16), (16,15), (6,5), (7,6), (9,8)]⟩,
  ⟨(156631/7200), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(24951/1120), [(4,3), (15,14), (14,13), (13,12), (11,10), (17,17), (3,3)]⟩,
  ⟨(36487/1600), [(5,4), (13,12), (11,10), (20,21), (16,16), (19,20), (15,15)]⟩,
  ⟨(129457/5600), [(5,4), (6,5), (9,8), (2,2), (19,20), (15,15), (21,23)]⟩,
  ⟨(320537/13600), [(5,4), (11,10), (16,16), (19,20), (15,15), (14,14), (4,4)]⟩,
  ⟨(363817/15200), [(10,9), (1,1), (15,15), (2,2), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint20Paths3_checked :
    ramseyCellCheck 33 (449/800) (563/80) (363817/15200) (⟨0, by decide⟩ : Fin 22) (26639/1440)
      ramseyMidpoint20Paths3 = true := by decide +kernel

private def ramseyMidpoint20Paths4 : List (RamseyCell 22) := [
  ⟨(137327/5600), [(9,8), (15,15), (18,19), (14,14), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(40079/1600), [(18,19), (14,14), (17,18), (13,13), (12,12), (11,11), (9,9)]⟩,
  ⟨(162559/6400), [(17,18), (1,1), (2,2), (3,3), (4,4), (18,20), (20,23)]⟩,
  ⟨(351069/13600), [(13,13), (16,17), (11,11), (18,20), (9,9), (14,15), (17,19)]⟩,
  ⟨(231823/8800), [(1,1), (18,20), (20,23), (9,9), (17,19), (19,22), (16,18)]⟩,
  ⟨(863/32), [(1,1), (2,2), (4,4), (13,14), (16,18), (12,13), (18,21), (20,24)]⟩,
  ⟨(241701/8800), [(1,1), (8,8), (16,18), (18,21), (15,17), (11,12)]⟩,
  ⟨(22473/800), [(1,1), (3,3), (12,13), (15,17), (11,12), (10,11)]⟩,
  ⟨(45467/1600), [(7,7), (15,17), (11,12), (19,23), (10,11), (9,10)]⟩,
  ⟨(443017/15200), [(7,7), (5,5), (11,12), (14,16), (10,11), (9,10), (8,9)]⟩,
  ⟨(47263/1600), [(6,6), (14,16), (10,11), (18,22), (9,10), (8,9), (12,14)]⟩,
  ⟨(460079/15200), [(4,4), (10,11), (13,15), (9,10), (8,9), (7,8), (6,7)]⟩
]
private theorem ramseyMidpoint20Paths4_checked :
    ramseyCellCheck 33 (449/800) (563/80) (460079/15200) (⟨0, by decide⟩ : Fin 22) (363817/15200)
      ramseyMidpoint20Paths4 = true := by decide +kernel

private def ramseyMidpoint20Paths5 : List (RamseyCell 22) := [
  ⟨(49059/1600), [(13,15), (9,10), (17,21), (8,9), (7,8), (6,7)]⟩,
  ⟨(274921/8800), [(3,3), (9,10), (12,14), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(151783/4800), [(12,14), (8,9), (14,17), (7,8), (6,7), (13,16), (15,19)]⟩,
  ⟨(51243/1600), [(12,14), (14,17), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(78331/2400), [(8,9), (11,13), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(11,13), (17,22), (20,27), (6,7), (5,6), (4,5), (3,4)]⟩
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

theorem ramseySlab20 :
    ∀ u ∈ Set.Icc ((221/400) : ℝ) (57/100), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (221/400) (57/100)
  convert ramseyMidpoint20 using 1 <;> norm_num

private def ramseyMidpoint21Paths0 : List (RamseyCell 22) := [
  ⟨(2143/4800), [(7,1), (10,2), (6,1), (9,2), (4,1), (3,1)]⟩,
  ⟨(14499/15200), [(10,2), (12,3), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(3637/2400), [(6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(3163/1600), [(9,2), (11,3), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(3951/1600), [(9,2), (11,3), (5,1), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(21607/7200), [(5,1), (8,2), (4,1), (12,4), (3,1), (2,1), (6,2)]⟩,
  ⟨(5803/1600), [(8,2), (10,3), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(58493/15200), [(10,3), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(4839/1120), [(10,3), (18,8), (15,6), (7,2), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(22987/4800), [(4,1), (9,3), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(76087/15200), [(7,2), (9,3), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(4503/800), [(11,4), (17,8), (14,6), (6,2), (8,3), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint21Paths0_checked :
    ramseyCellCheck 33 (463/800) (563/80) (4503/800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint21Paths0 = true := by decide +kernel

private def ramseyMidpoint21Paths1 : List (RamseyCell 22) := [
  ⟨(93699/15200), [(4,1), (18,9), (19,10), (6,2), (8,3), (2,1), (5,2), (1,1)]⟩,
  ⟨(48007/7200), [(19,10), (15,7), (10,4), (16,8), (13,6), (5,2), (7,3), (4,2)]⟩,
  ⟨(34099/4800), [(6,2), (10,4), (13,6), (17,9), (5,2), (7,3), (1,1), (4,2)]⟩,
  ⟨(49151/6400), [(10,4), (13,6), (18,10), (11,5), (9,4), (15,8), (1,1), (4,2)]⟩,
  ⟨(19753/2400), [(3,1), (11,5), (9,4), (12,6), (16,9), (17,10), (13,7)]⟩,
  ⟨(144647/16800), [(11,5), (15,8), (12,6), (17,10), (4,2), (6,3)]⟩,
  ⟨(14511/1600), [(15,8), (16,9), (17,10), (13,7), (4,2), (6,3), (11,6)]⟩,
  ⟨(22969/2400), [(9,4), (17,10), (19,12), (10,5), (4,2), (6,3), (15,9), (16,10)]⟩,
  ⟨(16363/1600), [(7,3), (13,7), (10,5), (14,8), (15,9), (16,10), (17,11), (9,5)]⟩,
  ⟨(25747/2400), [(10,5), (14,8), (15,9), (16,10), (18,12), (9,5), (3,2)]⟩,
  ⟨(9133/800), [(15,9), (16,10), (8,4), (6,3), (12,7), (9,5), (1,1), (3,2)]⟩,
  ⟨(25309/2080), [(8,4), (12,7), (4,2), (13,8), (14,9), (10,6), (16,11), (11,7)]⟩
]
private theorem ramseyMidpoint21Paths1_checked :
    ramseyCellCheck 33 (463/800) (563/80) (25309/2080) (⟨0, by decide⟩ : Fin 22) (4503/800)
      ramseyMidpoint21Paths1 = true := by decide +kernel

private def ramseyMidpoint21Paths2 : List (RamseyCell 22) := [
  ⟨(61879/4800), [(2,1), (14,9), (15,10), (7,4), (5,3), (8,5), (12,8)]⟩,
  ⟨(15399/1120), [(4,2), (10,6), (7,4), (11,7), (12,8), (13,9), (9,6)]⟩,
  ⟨(34081/2400), [(2,1), (11,7), (12,8), (13,9), (15,11), (6,4)]⟩,
  ⟨(83477/5600), [(11,7), (12,8), (13,9), (5,3), (3,2), (9,6), (6,4), (10,7), (4,3)]⟩,
  ⟨(12147/800), [(13,9), (5,3), (3,2), (1,1), (10,7), (11,8)]⟩,
  ⟨(114007/7200), [(8,5), (5,3), (9,6), (10,7), (11,8), (4,3)]⟩,
  ⟨(13073/800), [(5,3), (9,6), (10,7), (11,8), (12,9), (4,3), (2,2)]⟩,
  ⟨(122341/7200), [(9,6), (10,7), (11,8), (13,10), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(111919/6400), [(10,7), (11,8), (3,2), (1,1), (4,3), (8,6), (9,7)]⟩,
  ⟨(5227/288), [(6,4), (3,2), (7,5), (8,6), (9,7), (2,2)]⟩,
  ⟨(119327/6400), [(3,2), (7,5), (8,6), (9,7), (10,8), (2,2)]⟩,
  ⟨(200679/10400), [(7,5), (8,6), (9,7), (11,9), (5,4), (2,2), (6,5)]⟩
]
private theorem ramseyMidpoint21Paths2_checked :
    ramseyCellCheck 33 (463/800) (563/80) (200679/10400) (⟨0, by decide⟩ : Fin 22) (25309/2080)
      ramseyMidpoint21Paths2 = true := by decide +kernel

private def ramseyMidpoint21Paths3 : List (RamseyCell 22) := [
  ⟨(109831/5600), [(8,6), (14,12), (19,18), (5,4), (2,2), (6,5)]⟩,
  ⟨(25347/1280), [(3,2), (9,7), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(9731/480), [(9,7), (4,3), (1,1), (5,4), (2,2), (7,6)]⟩,
  ⟨(100099/4800), [(12,10), (18,17), (21,21), (17,16), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(51433/2400), [(4,3), (16,15), (15,14), (14,13), (8,7), (3,3)]⟩,
  ⟨(21131/960), [(4,3), (5,4), (6,5), (12,11), (17,17), (20,21), (3,3)]⟩,
  ⟨(35479/1600), [(15,14), (14,13), (18,18), (12,11), (20,21), (16,16), (3,3)]⟩,
  ⟨(236793/10400), [(5,4), (6,5), (8,7), (2,2), (16,16), (19,20), (3,3), (4,4)]⟩,
  ⟨(315539/13600), [(12,11), (10,9), (19,20), (15,15), (14,14), (4,4)]⟩,
  ⟨(320623/13600), [(11,10), (19,20), (21,23), (15,15), (2,2), (3,3), (4,4)]⟩,
  ⟨(135759/5600), [(9,8), (15,15), (18,19), (14,14), (13,13), (12,12), (11,11)]⟩,
  ⟨(158927/6400), [(18,19), (20,22), (17,18), (13,13), (12,12), (11,11), (5,5)]⟩
]
private theorem ramseyMidpoint21Paths3_checked :
    ramseyCellCheck 33 (463/800) (563/80) (158927/6400) (⟨0, by decide⟩ : Fin 22) (200679/10400)
      ramseyMidpoint21Paths3 = true := by decide +kernel

private def ramseyMidpoint21Paths4 : List (RamseyCell 22) := [
  ⟨(142241/5600), [(17,18), (13,13), (12,12), (11,11), (10,10), (8,8), (14,15)]⟩,
  ⟨(270583/10400), [(1,1), (11,11), (10,10), (9,9), (17,19), (19,22), (13,14)]⟩,
  ⟨(127879/4800), [(11,11), (10,10), (17,19), (19,22), (13,14), (16,18), (12,13)]⟩,
  ⟨(240007/8800), [(10,10), (9,9), (8,8), (16,18), (18,21), (12,13), (15,17), (11,12)]⟩,
  ⟨(22333/800), [(1,1), (7,7), (12,13), (15,17), (11,12), (19,23), (10,11)]⟩,
  ⟨(4569/160), [(8,8), (7,7), (15,17), (17,20), (11,12), (14,16), (10,11), (9,10)]⟩,
  ⟨(46591/1600), [(7,7), (5,5), (14,16), (10,11), (18,22), (9,10), (8,9)]⟩,
  ⟨(5755/192), [(4,4), (16,19), (10,11), (13,15), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(514247/16800), [(4,4), (13,15), (15,18), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(149431/4800), [(3,3), (9,10), (12,14), (8,9), (7,8), (6,7), (10,12)]⟩,
  ⟨(431797/13600), [(12,14), (14,17), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(154987/4800), [(8,9), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint21Paths4_checked :
    ramseyCellCheck 33 (463/800) (563/80) (154987/4800) (⟨0, by decide⟩ : Fin 22) (158927/6400)
      ramseyMidpoint21Paths4 = true := by decide +kernel

private def ramseyMidpoint21Paths5 : List (RamseyCell 22) := [
  ⟨(288649/8800), [(11,13), (13,16), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(13,16), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩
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

theorem ramseySlab21 :
    ∀ u ∈ Set.Icc ((57/100) : ℝ) (47/80), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (57/100) (47/80)
  convert ramseyMidpoint21 using 1 <;> norm_num

private def ramseyMidpoint22Paths0 : List (RamseyCell 22) := [
  ⟨(71/128), [(10,2), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(407/320), [(12,3), (6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(5563/3200), [(9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(73391/30400), [(15,5), (11,3), (5,1), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(195/64), [(5,1), (8,2), (14,5), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(109377/30400), [(5,1), (10,3), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(126191/30400), [(12,4), (15,6), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(7717/1600), [(4,1), (9,3), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(8807/1600), [(11,4), (14,6), (6,2), (12,5), (2,1), (1,1)]⟩,
  ⟨(19489/3200), [(18,9), (19,10), (12,5), (8,3), (2,1), (5,2), (1,1)]⟩,
  ⟨(10701/1600), [(12,5), (10,4), (13,6), (5,2), (11,5), (1,1)]⟩,
  ⟨(23277/3200), [(16,8), (17,9), (18,10), (11,5), (7,3), (1,1), (4,2)]⟩
]
private theorem ramseyMidpoint22Paths0_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (23277/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint22Paths0 = true := by decide +kernel

private def ramseyMidpoint22Paths1 : List (RamseyCell 22) := [
  ⟨(2519/320), [(3,1), (11,5), (9,4), (12,6), (4,2), (10,5)]⟩,
  ⟨(93601/11200), [(11,5), (15,8), (12,6), (17,10), (1,1), (6,3)]⟩,
  ⟨(14489/1600), [(3,1), (5,2), (17,10), (18,11), (10,5), (8,4), (11,6)]⟩,
  ⟨(6903/704), [(5,2), (13,7), (10,5), (14,8), (15,9), (16,10), (9,5)]⟩,
  ⟨(33301/3200), [(5,2), (10,5), (14,8), (2,1), (4,2), (1,1), (9,5), (3,2)]⟩,
  ⟨(193409/17600), [(10,5), (15,9), (16,10), (18,12), (12,7), (1,1), (3,2)]⟩,
  ⟨(3787/320), [(8,4), (2,1), (12,7), (13,8), (14,9), (10,6), (16,11), (11,7)]⟩,
  ⟨(40877/3200), [(6,3), (13,8), (14,9), (16,11), (7,4), (5,3), (8,5), (12,8)]⟩,
  ⟨(371947/27200), [(4,2), (10,6), (7,4), (11,7), (12,8), (13,9), (14,10), (9,6)]⟩,
  ⟨(68657/4800), [(7,4), (12,8), (5,3), (3,2), (9,6), (6,4), (10,7)]⟩,
  ⟨(80311/5440), [(12,8), (8,5), (3,2), (9,6), (10,7), (4,3)]⟩,
  ⟨(74339/4800), [(14,10), (8,5), (5,3), (9,6), (10,7), (11,8), (4,3)]⟩
]
private theorem ramseyMidpoint22Paths1_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (74339/4800) (⟨0, by decide⟩ : Fin 22) (23277/3200)
      ramseyMidpoint22Paths1 = true := by decide +kernel

private def ramseyMidpoint22Paths2 : List (RamseyCell 22) := [
  ⟨(433753/27200), [(8,5), (9,6), (10,7), (11,8), (12,9), (4,3)]⟩,
  ⟨(80021/4800), [(9,6), (10,7), (11,8), (13,10), (7,5), (4,3), (8,6)]⟩,
  ⟨(465951/27200), [(10,7), (6,4), (1,1), (7,5), (8,6), (2,2)]⟩,
  ⟨(85703/4800), [(12,9), (6,4), (3,2), (7,5), (8,6), (9,7), (2,2)]⟩,
  ⟨(498149/27200), [(6,4), (7,5), (8,6), (9,7), (5,4)]⟩,
  ⟨(394211/20800), [(3,2), (7,5), (8,6), (4,3), (10,8), (5,4), (2,2)]⟩,
  ⟨(216519/11200), [(16,14), (15,13), (1,1), (19,18), (5,4), (2,2), (6,5)]⟩,
  ⟨(530347/27200), [(3,2), (9,7), (1,1), (5,4), (6,5)]⟩,
  ⟨(32089/1600), [(3,2), (9,7), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(111991/5440), [(12,10), (21,21), (17,16), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(33983/1600), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(592153/27200), [(16,15), (15,14), (14,13), (13,12), (11,10), (20,21), (3,3)]⟩
]
private theorem ramseyMidpoint22Paths2_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (592153/27200) (⟨0, by decide⟩ : Fin 22) (74339/4800)
      ramseyMidpoint22Paths2 = true := by decide +kernel

private def ramseyMidpoint22Paths3 : List (RamseyCell 22) := [
  ⟨(69831/3200), [(15,14), (21,22), (18,18), (12,11), (20,21), (16,16)]⟩,
  ⟨(252001/11200), [(4,3), (5,4), (1,1), (7,6), (2,2), (16,16), (19,20), (3,3)]⟩,
  ⟨(36957/1600), [(5,4), (7,6), (19,20), (21,23), (18,19), (3,3), (4,4)]⟩,
  ⟨(60659/2560), [(16,16), (21,23), (15,15), (18,19), (2,2), (3,3), (4,4)]⟩,
  ⟨(38851/1600), [(7,6), (18,19), (20,22), (17,18), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(318447/12800), [(14,14), (17,18), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(8149/320), [(13,13), (12,12), (2,2), (3,3), (5,5), (17,19), (19,22)]⟩,
  ⟨(333599/12800), [(1,1), (2,2), (3,3), (7,7), (13,14), (16,18)]⟩,
  ⟨(42639/1600), [(1,1), (2,2), (4,4), (16,18), (18,21), (15,17)]⟩,
  ⟨(131159/4800), [(1,1), (2,2), (6,6), (12,13), (15,17), (11,12), (21,26), (19,23)]⟩,
  ⟨(44533/1600), [(1,1), (2,2), (12,13), (21,26), (11,12), (10,11)]⟩,
  ⟨(591187/20800), [(1,1), (5,5), (11,12), (14,16), (10,11), (9,10)]⟩
]
private theorem ramseyMidpoint22Paths3_checked :
    ramseyCellCheck 33 (947/1600) (1203/160) (591187/20800) (⟨0, by decide⟩ : Fin 22) (592153/27200)
      ramseyMidpoint22Paths3 = true := by decide +kernel

private def ramseyMidpoint22Paths4 : List (RamseyCell 22) := [
  ⟨(47113/1600), [(2,2), (14,16), (16,19), (10,11), (13,15), (9,10), (8,9), (7,8)]⟩,
  ⟨(532473/17600), [(4,4), (13,15), (19,24), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(49667/1600), [(3,3), (9,10), (12,14), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(51047/1600), [(2,2), (18,23), (14,17), (8,9), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(51993/1600), [(11,13), (17,22), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨33, [(13,16), (7,8), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩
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

theorem ramseySlab22 :
    ∀ u ∈ Set.Icc ((47/80) : ℝ) (477/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (47/80) (477/800)
  convert ramseyMidpoint22 using 1 <;> norm_num
