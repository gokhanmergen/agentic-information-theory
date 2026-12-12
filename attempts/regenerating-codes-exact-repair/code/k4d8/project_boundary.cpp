// Enumerate one-edge extensions of the December 8 hybrid family. A missing
// closed mask Z yields upper bounds h(Z-a)+h(Z-b)-h(Z-a-b) and lower bounds
// h(Z-c). Store only rows with three distinct removable non-forced edges.
#define main hybrid_builder_main
#include "build_hybrid9.cpp"
#undef main
#include <set>
#include <stdexcept>

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    int caps[] = {0, 8, 10, 10, 0, 0};
    HybridSystem sys(9, 4, caps, 12);
    std::ifstream in(std::string(argv[1]) + "_orbits.bin", std::ios::binary);
    M x;
    while (in.read(reinterpret_cast<char*>(&x), sizeof x))
        sys.get_or_add_orbit(x, true);
    if (sys.orbits.size()!=27060) throw std::runtime_error("wrong input family");
    std::unordered_set<M,H128> boundary;
    const M one = 1;
    for (M base : sys.orbits) {
        for (int e=9;e<81;e++) if (!(base>>e & 1)) {
            M z=base | one<<e;
            if (sys.close(z)!=z || sys.in_family(z)) continue;
            boundary.insert(canonical_repair_mask(z,9,sys.edge_idx,sys.out_mask));
        }
    }
    std::cerr<<boundary.size()<<" boundary orbits\n";
    std::vector<M> ordered(boundary.begin(),boundary.end());
    std::sort(ordered.begin(),ordered.end());
    std::ofstream out(argv[2],std::ios::binary);
    std::ofstream witness(std::string(argv[2])+".witness",std::ios::binary);
    std::set<std::array<int,4>> seen;
    int used=0;
    for (M z : ordered) {
        std::vector<std::pair<int,int>> cuts;
        for (int a=9;a<81;a++) {
            if (!(z>>a&1) || (z>>((a-9)/8)&1)) continue;
            M y=z^(one<<a);
            if (!sys.in_family(y)) continue;
            int id=sys.get_or_add_orbit(y,false);
            if (id<0) throw std::runtime_error("missing orbit");
            cuts.emplace_back(a,id);
        }
        if (cuts.size()<3) continue;
        used++;
        for (auto [a,i] : cuts) for (auto [b,j] : cuts) if (a<b) {
            int k=sys.get_or_add_orbit(z^(one<<a)^(one<<b),false);
            if (k<0) throw std::runtime_error("missing base");
            for (auto [c,l] : cuts) if (c!=a && c!=b && l!=i && l!=j) {
                std::array<int,4> row={k,std::min(i,j),std::max(i,j),l};
                if (seen.insert(row).second) {
                    out.write(reinterpret_cast<char*>(row.data()),16);
                    witness.write(reinterpret_cast<char*>(&z),16);
                    for (int edge : {a,b,c})
                        witness.put(static_cast<char>(edge));
                }
            }
        }
    }
    std::cout<<used<<" relevant boundary orbits, "<<seen.size()<<" projected rows\n";
    return out && witness ? 0 : 1;
}
