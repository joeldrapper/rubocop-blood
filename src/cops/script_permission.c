/* Lint/ScriptPermission: Ruby's `File::Stat#executable?` (`rb_stat_x`), which
 * needs the file's owner and group and the process's groups. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

/* Ruby's `rb_group_member`. */
static int group_member(gid_t gid) {
    if (getgid() == gid || getegid() == gid) return 1;
    int n = getgroups(0, NULL);
    if (n <= 0) return 0;
    gid_t *groups = calloc((size_t) n, sizeof(gid_t));
    if (!groups) return 0;
    n = getgroups(n, groups);
    int found = 0;
    for (int i = 0; i < n && !found; i++) found = groups[i] == gid;
    free(groups);
    return found;
}

/* Whether the file at `path` is executable; also true when it cannot be
 * statted (it does not exist). */
int32_t rn_file_executable(const uint8_t *path, size_t length) {
    char *name = malloc(length + 1);
    if (!name) return 1;
    memcpy(name, path, length);
    name[length] = 0;
    struct stat st;
    int failed = stat(name, &st);
    free(name);
    if (failed) return 1;
    uid_t euid = geteuid();
    if (euid == 0) return (st.st_mode & 0111) != 0;
    if (st.st_uid == euid) return (st.st_mode & 0100) != 0;
    if (group_member(st.st_gid)) return (st.st_mode & 0010) != 0;
    return (st.st_mode & 0001) != 0;
}
