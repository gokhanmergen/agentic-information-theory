import pickle
D = pickle.load(open("loop_4_2.pkl", "rb"))
H = pickle.load(open("hand_wit_4_2.pkl", "rb"))
hit = {r: w for r, w in H.items() if r in D["left"]}
D.setdefault("recipe_wit", {}).update(hit)
D["left"] = [r for r in D["left"] if r not in hit]
print("hand witnesses applied:", len(hit), "left:", len(D["left"]))
pickle.dump(D, open("loop_4_2.pkl", "wb"))
